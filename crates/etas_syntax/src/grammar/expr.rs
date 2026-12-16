use crate::{Diagnostic, Keyword, Punct, Span, SyntaxDiagnosticCode, TokenKind, ast::*};

use crate::parser::Parser;

mod postfix;

impl Parser<'_> {
    pub(crate) fn expr(&mut self) -> Expr {
        self.with_body_recursion(Expr::Error, |parser| {
            let mut expr = parser.lambda_or_pipeline();
            let mut chain = 0;
            while parser.cursor.at_keyword(Keyword::With) && parser.body_chain_step(&mut chain) {
                parser.cursor.bump();
                let handler = parser.handler_arg_expr();
                let block_handler = matches!(handler, HandlerArg::Block(_));
                let span = expr.span().cover(handler.span());
                expr = Expr::Handle(HandleExpr {
                    body: Box::new(expr),
                    handler,
                    span,
                });
                if block_handler {
                    // A braced handler delimits its operand. The following operators
                    // continue the application expression (e.g. `e with { ... }.field`).
                    expr = parser.postfix_tail(expr);
                    expr = parser.binary_tail(expr, 0);
                    expr = parser.stage_compose_tail(expr);
                    expr = parser.list_cons_tail(expr);
                    expr = parser.pipeline_tail(expr);
                }
            }
            expr
        })
    }

    pub(crate) fn expr_before_block(&mut self) -> Expr {
        let previous = self.record_expr_enabled;
        self.record_expr_enabled = false;
        let expr = self.expr();
        self.record_expr_enabled = previous;
        expr
    }

    pub(crate) fn with_record_expressions<T>(&mut self, parse: impl FnOnce(&mut Self) -> T) -> T {
        let previous = self.record_expr_enabled;
        self.record_expr_enabled = true;
        let result = parse(self);
        self.record_expr_enabled = previous;
        result
    }

    pub(crate) fn lambda_or_pipeline(&mut self) -> Expr {
        if self.cursor.at_ident_like()
            && self.cursor.nth(1).kind == TokenKind::Punct(Punct::FatArrow)
        {
            let name = self.name("expected lambda parameter");
            self.cursor.bump();
            let body = self.lambda_body();
            let span = name.span.cover(lambda_body_span(&body));
            return Expr::Lambda(LambdaExpr {
                params: LambdaParams::Ident(name),
                body,
                span,
            });
        }

        if self.cursor.at_punct(Punct::LParen) && self.looks_like_lambda_param_list() {
            let start = self.cursor.peek().span;
            self.expect_punct(Punct::LParen, "expected lambda parameter list");
            let params = self.comma_list(Punct::RParen, |this| {
                if this.cursor.at_ident_like()
                    && this.slice(this.cursor.peek().span) != "self"
                    && matches!(
                        this.cursor.nth(1).kind,
                        TokenKind::Punct(Punct::Comma | Punct::RParen)
                    )
                {
                    let name = this.name("expected lambda parameter");
                    Param {
                        span: name.span,
                        name,
                        ty: ParamType::Inferred,
                        default: None,
                        annotations: vec![],
                    }
                } else {
                    this.param(false)
                }
            });
            self.expect_punct(Punct::RParen, "expected `)` after lambda parameters");
            for param in &params {
                for annotation in &param.annotations {
                    self.diagnostics.push(Diagnostic::syntax(
                        SyntaxDiagnosticCode::InvalidItem,
                        annotation.span,
                        "anonymous flow parameters cannot be injected",
                    ));
                }
                if let Some(default) = &param.default {
                    self.diagnostics.push(Diagnostic::syntax(
                        SyntaxDiagnosticCode::InvalidItem,
                        default.span(),
                        "anonymous flow parameters cannot have defaults",
                    ));
                }
            }
            self.expect_punct(Punct::FatArrow, "expected `=>` after lambda parameters");
            let body = self.lambda_body();
            let span = start.cover(lambda_body_span(&body));
            return Expr::Lambda(LambdaExpr {
                params: LambdaParams::ParamList(params),
                body,
                span,
            });
        }

        self.pipeline_expr()
    }

    fn braced_body_is_block(&self) -> bool {
        self.cursor.at_punct(Punct::LBrace)
            && (self.cursor.nth(1).kind == TokenKind::Punct(Punct::RBrace)
                || !self.looks_like_brace_literal_body())
    }

    pub(crate) fn lambda_body(&mut self) -> LambdaBody {
        if self.braced_body_is_block() {
            LambdaBody::Block(self.block())
        } else {
            LambdaBody::Expr(Box::new(self.expr()))
        }
    }

    pub(crate) fn pipeline_expr(&mut self) -> Expr {
        let input = self.list_cons_expr();
        self.pipeline_tail(input)
    }

    fn pipeline_tail(&mut self, input: Expr) -> Expr {
        let mut stages = Vec::new();
        while self.cursor.eat_punct(Punct::TildeArrow).is_some() {
            stages.push(self.pipeline_stage());
        }
        if stages.is_empty() {
            input
        } else {
            let span = input.span().cover(stages.last().unwrap().span);
            Expr::Pipeline(PipelineExpr {
                input: Box::new(input),
                stages,
                span,
            })
        }
    }

    pub(crate) fn list_cons_expr(&mut self) -> Expr {
        self.with_body_recursion(Expr::Error, Self::list_cons_expr_inner)
    }

    fn list_cons_expr_inner(&mut self) -> Expr {
        let head = self.stage_compose_expr();
        self.list_cons_tail(head)
    }

    fn list_cons_tail(&mut self, head: Expr) -> Expr {
        if self.cursor.eat_punct(Punct::ColonColon).is_none() {
            return head;
        }
        let tail = self.list_cons_expr();
        let span = head.span().cover(tail.span());
        Expr::ListCons {
            head: Box::new(head),
            tail: Box::new(tail),
            span,
        }
    }

    pub(crate) fn stage_compose_expr(&mut self) -> Expr {
        let first = self.binary_expr(0);
        self.stage_compose_tail(first)
    }

    fn stage_compose_tail(&mut self, first: Expr) -> Expr {
        if !self.cursor.at_punct(Punct::Pipe) {
            return first;
        }
        let first_span = first.span();
        let mut stages = vec![PipelineStage {
            expr: Box::new(first),
            span: first_span,
        }];
        while self.cursor.eat_punct(Punct::Pipe).is_some() {
            let expr = self.binary_expr(0);
            stages.push(PipelineStage {
                span: expr.span(),
                expr: Box::new(expr),
            });
        }
        let span = stages
            .first()
            .unwrap()
            .span
            .cover(stages.last().unwrap().span);
        Expr::StageCompose(StageComposeExpr { stages, span })
    }

    pub(crate) fn pipeline_stage(&mut self) -> PipelineStage {
        let expr = self.list_cons_expr();
        let span = expr.span();
        PipelineStage {
            expr: Box::new(expr),
            span,
        }
    }

    pub(crate) fn binary_expr(&mut self, min_prec: u8) -> Expr {
        self.with_body_recursion(Expr::Error, |parser| parser.binary_expr_inner(min_prec))
    }

    fn binary_expr_inner(&mut self, min_prec: u8) -> Expr {
        let lhs = self.unary_expr();
        self.binary_tail(lhs, min_prec)
    }

    fn binary_tail(&mut self, mut lhs: Expr, min_prec: u8) -> Expr {
        let mut chain = 0;
        while let Some((op, prec)) = self.binary_op() {
            if prec < min_prec {
                break;
            }
            if !self.body_chain_step(&mut chain) {
                break;
            }
            self.cursor.bump();
            let rhs = self.binary_expr(prec + 1);
            let span = lhs.span().cover(rhs.span());
            lhs = Expr::Binary(BinaryExpr {
                lhs: Box::new(lhs),
                op,
                rhs: Box::new(rhs),
                span,
            });
        }
        lhs
    }

    pub(crate) fn unary_expr(&mut self) -> Expr {
        self.with_body_recursion(Expr::Error, Self::unary_expr_inner)
    }

    fn unary_expr_inner(&mut self) -> Expr {
        if self.cursor.at_punct(Punct::Caret) {
            return self.reflect_expr();
        }
        let op = if self.cursor.eat_punct(Punct::Bang).is_some() {
            Some(UnaryOp::Not)
        } else if self.cursor.eat_punct(Punct::Minus).is_some() {
            Some(UnaryOp::Neg)
        } else {
            None
        };
        if let Some(op) = op {
            let expr = self.unary_expr();
            let span = expr.span();
            Expr::Unary(UnaryExpr {
                op,
                expr: Box::new(expr),
                span,
            })
        } else {
            self.postfix_expr()
        }
    }

    pub(crate) fn primary_expr(&mut self) -> Expr {
        if self.cursor.at_keyword(Keyword::True) || self.cursor.at_keyword(Keyword::False) {
            let token = self.cursor.bump();
            return Expr::Literal(Literal::Bool {
                value: token.kind == TokenKind::Keyword(Keyword::True),
                span: token.span,
            });
        }
        match self.cursor.peek().kind {
            TokenKind::Punct(Punct::At) => {
                let annotations = self.local_annotations();
                self.local_annotated_block(annotations)
            }
            TokenKind::IntLit => {
                let token = self.cursor.bump();
                Expr::Literal(Literal::Int {
                    text: self.slice(token.span).to_string(),
                    span: token.span,
                })
            }
            TokenKind::FloatLit => {
                let token = self.cursor.bump();
                Expr::Literal(Literal::Float {
                    text: self.slice(token.span).to_string(),
                    span: token.span,
                })
            }
            TokenKind::StringLit => {
                let token = self.cursor.bump();
                Expr::Literal(Literal::String {
                    value: unquote_string(self.slice(token.span)),
                    span: token.span,
                })
            }
            TokenKind::CharLit => {
                let token = self.cursor.bump();
                match unquote_char(self.slice(token.span)) {
                    Some(value) => Expr::Literal(Literal::Char {
                        value,
                        span: token.span,
                    }),
                    None => {
                        self.diagnostics.push(Diagnostic::syntax(
                            SyntaxDiagnosticCode::InvalidExpression,
                            token.span,
                            "character literal must contain exactly one valid character",
                        ));
                        Expr::Error(token.span)
                    }
                }
            }
            TokenKind::Keyword(Keyword::If) => self.if_expr(),
            TokenKind::Keyword(Keyword::Match) => self.match_expr(),
            TokenKind::Keyword(Keyword::Perform) => self.perform_expr(),
            TokenKind::Keyword(Keyword::Handle) => self.handle_expr(),
            TokenKind::Keyword(Keyword::Handler) => self.handler_expr(),
            TokenKind::Punct(Punct::LBrace)
                if self.record_expr_enabled && self.looks_like_brace_literal_body() =>
            {
                self.brace_literal_expr()
            }
            TokenKind::Punct(Punct::LBrace) => Expr::Block(BlockExpr {
                block: self.block(),
            }),
            TokenKind::Punct(Punct::LBracket) => self.with_record_expressions(Self::list_expr),
            TokenKind::Punct(Punct::LParen) => {
                self.with_record_expressions(Self::tuple_or_group_expr)
            }
            TokenKind::Punct(Punct::Hash) => self.with_record_expressions(Self::set_expr),
            _ if self.cursor.at_ident_like() => self.path_or_record_expr(),
            _ => {
                let span = self.cursor.peek().span;
                self.bump_error(
                    SyntaxDiagnosticCode::InvalidExpression,
                    "expected expression",
                );
                Expr::Error(span)
            }
        }
    }

    pub(crate) fn path_or_record_expr(&mut self) -> Expr {
        let mut path = self.expr_path();
        let owner_args = if self.cursor.at_punct(Punct::Lt)
            && self.bracket_group_followed_by(Punct::ColonColon)
        {
            self.type_args()
        } else {
            vec![]
        };
        if self.cursor.at_punct(Punct::ColonColon)
            && self.cursor.nth(1).kind.is_ident_like()
            && !self.looks_like_spec_method_selection()
        {
            if !owner_args.is_empty() && self.call_follows_generic_arguments(2) {
                self.cursor.bump();
                let method = self.name("expected associated method");
                let generic_args = self.generic_args();
                let args = self.arg_list();
                let span = path.span.cover(self.previous_span());
                return Expr::MethodCall(MethodCallExpr {
                    receiver: Box::new(Expr::Path(path)),
                    associated: true,
                    method,
                    owner_args,
                    generic_args,
                    args,
                    span,
                });
            }
            if !self.call_follows_generic_arguments(2) {
                self.member_name(&mut path);
            }
        }
        let generic_args = if !owner_args.is_empty() {
            owner_args.into_iter().map(GenericArg::Type).collect()
        } else if self.record_expr_enabled
            && self.cursor.at_punct(Punct::Lt)
            && self.bracket_group_followed_by(Punct::LBrace)
        {
            self.generic_args()
        } else {
            Vec::new()
        };
        if self.record_expr_enabled
            && self.cursor.at_punct(Punct::LBrace)
            && self.looks_like_record_expr_body()
        {
            return self.record_expr(Some(path), generic_args);
        }
        Expr::Path(path)
    }

    fn expr_path(&mut self) -> Path {
        let first = self.name("expected path segment");
        let mut span = first.span;
        let mut segments = vec![first];
        while self.cursor.at_punct(Punct::Dot) && self.cursor.nth(1).kind.is_ident_like() {
            if self.call_follows_generic_arguments(2)
                || self.cursor.nth(2).kind == TokenKind::Punct(Punct::LBracket)
            {
                break;
            }
            self.cursor.bump();
            let segment = self.name("expected path segment after `.`");
            span = span.cover(segment.span);
            segments.push(segment);
        }
        Path {
            member: false,
            segments,
            span,
        }
    }

    pub(crate) fn record_expr(
        &mut self,
        path: Option<Path>,
        generic_args: Vec<GenericArg>,
    ) -> Expr {
        let start = path
            .as_ref()
            .map_or(self.cursor.peek().span, |path| path.span);
        self.expect_punct(Punct::LBrace, "expected `{` in record expression");
        if path.is_none() && self.cursor.at_punct(Punct::RBrace) {
            let end = self.expect_punct(Punct::RBrace, "expected `}` after empty brace literal");
            return Expr::EmptyRecordOrMap {
                span: start.cover(end),
            };
        }
        let mut fields = Vec::new();
        while !self.cursor.at_eof() && !self.cursor.at_punct(Punct::RBrace) {
            let before = self.cursor.position();
            fields.push(self.field_init());
            self.cursor.eat_punct(Punct::Comma);
            self.ensure_progress(before, "expected record field initializer");
        }
        let end = self.expect_punct(Punct::RBrace, "expected `}` after record expression");
        Expr::Record(RecordExpr {
            path,
            generic_args,
            fields,
            span: start.cover(end),
        })
    }

    pub(crate) fn brace_literal_expr(&mut self) -> Expr {
        // A named record field fixes the literal's kind before a lambda in its
        // value can contribute an unrelated `=>` at the same brace depth.
        if !self.looks_like_record_expr_body() && self.looks_like_map_expr_body() {
            return self.map_expr();
        }
        self.record_expr(None, Vec::new())
    }

    pub(crate) fn looks_like_record_expr_body(&self) -> bool {
        if !self.cursor.at_punct(Punct::LBrace) {
            return false;
        }
        match (&self.cursor.nth(1).kind, &self.cursor.nth(2).kind) {
            (TokenKind::Punct(Punct::RBrace), _) => true,
            (TokenKind::Ident, TokenKind::Punct(Punct::Eq)) => self.brace_body_has_no_statements(),
            (TokenKind::Ident, TokenKind::Punct(Punct::Comma | Punct::RBrace)) => true,
            (TokenKind::Ident, TokenKind::Ident | TokenKind::Keyword(_)) => false,
            _ => false,
        }
    }

    fn brace_body_has_no_statements(&self) -> bool {
        let mut depth = 0usize;
        let mut index = 3usize;
        loop {
            match self.cursor.nth(index).kind {
                TokenKind::Eof => return false,
                TokenKind::Punct(Punct::Semi) if depth == 0 => return false,
                TokenKind::Punct(Punct::RBrace) if depth == 0 => return true,
                TokenKind::Punct(Punct::LParen | Punct::LBracket | Punct::LBrace) => depth += 1,
                TokenKind::Punct(Punct::RParen | Punct::RBracket | Punct::RBrace) => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                _ => {}
            }
            index += 1;
        }
    }

    pub(crate) fn looks_like_brace_literal_body(&self) -> bool {
        if self.cursor.nth(1).kind.is_ident_like()
            && self.cursor.nth(2).kind == TokenKind::Punct(Punct::RBrace)
        {
            return false;
        }
        self.looks_like_record_expr_body() || self.looks_like_map_expr_body()
    }

    pub(crate) fn looks_like_map_expr_body(&self) -> bool {
        if !self.cursor.at_punct(Punct::LBrace) {
            return false;
        }
        if matches!(
            self.cursor.nth(1).kind,
            TokenKind::Keyword(
                Keyword::Let
                    | Keyword::Var
                    | Keyword::Return
                    | Keyword::Resume
                    | Keyword::Finish
                    | Keyword::Break
                    | Keyword::Continue
                    | Keyword::For
                    | Keyword::While
            )
        ) {
            return false;
        }
        let mut depth = 0usize;
        let mut idx = 1usize;
        loop {
            match self.cursor.nth(idx).kind {
                TokenKind::Eof => return false,
                TokenKind::Keyword(
                    Keyword::Let
                    | Keyword::Var
                    | Keyword::Return
                    | Keyword::Resume
                    | Keyword::Finish,
                ) if depth == 0 => return false,
                TokenKind::Punct(Punct::FatArrow) if depth == 0 => return true,
                TokenKind::Punct(Punct::Comma | Punct::Semi | Punct::RBrace) if depth == 0 => {
                    return false;
                }
                TokenKind::Punct(Punct::LParen | Punct::LBracket | Punct::LBrace) => depth += 1,
                TokenKind::Punct(Punct::RParen | Punct::RBracket | Punct::RBrace) => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                _ => {}
            }
            idx += 1;
        }
    }

    pub(crate) fn map_expr(&mut self) -> Expr {
        let start = self.expect_punct(Punct::LBrace, "expected `{` in map expression");
        if self.cursor.at_punct(Punct::RBrace) {
            let end = self.expect_punct(Punct::RBrace, "expected `}` after empty brace literal");
            return Expr::EmptyRecordOrMap {
                span: start.cover(end),
            };
        }

        let mut entries = Vec::new();
        while !self.cursor.at_eof() && !self.cursor.at_punct(Punct::RBrace) {
            let before = self.cursor.position();
            // At this level `=>` separates the entry, not a lambda. Grouped
            // expressions and the value still admit the full expression grammar.
            let key = self.pipeline_expr();
            self.expect_punct(Punct::FatArrow, "expected `=>` in map entry");
            let value = self.expr();
            let span = key.span().cover(value.span());
            entries.push(MapEntry { key, value, span });
            if self.cursor.eat_punct(Punct::Comma).is_none() {
                break;
            }
            self.ensure_progress(before, "expected map entry");
        }
        let end = self.expect_punct(Punct::RBrace, "expected `}` after map expression");
        Expr::Map(MapExpr {
            entries,
            span: start.cover(end),
        })
    }

    pub(crate) fn set_expr(&mut self) -> Expr {
        let hash = self.expect_punct(Punct::Hash, "expected `#` in set expression");
        self.expect_punct(Punct::LBrace, "expected `{` after `#` in set expression");
        let elems = self.comma_list(Punct::RBrace, |this| this.expr());
        let end = self.expect_punct(Punct::RBrace, "expected `}` after set expression");
        Expr::Set {
            elems,
            span: hash.cover(end),
        }
    }

    pub(crate) fn field_init(&mut self) -> FieldInit {
        let name = self.name("expected field name");
        if self.cursor.eat_punct(Punct::Eq).is_some() {
            let value = self.expr();
            FieldInit::Named { name, value }
        } else {
            FieldInit::Shorthand(name)
        }
    }

    pub(crate) fn list_expr(&mut self) -> Expr {
        let start = self.expect_punct(Punct::LBracket, "expected `[`");
        if self.cursor.at_punct(Punct::RBracket) {
            let end = self.expect_punct(Punct::RBracket, "expected `]` after sequence literal");
            return Expr::EmptySequence {
                span: start.cover(end),
            };
        }

        let first = self.expr();
        if self.cursor.eat_punct(Punct::Semi).is_some() {
            let mut elems = vec![first];
            while !self.cursor.at_eof() && !self.cursor.at_punct(Punct::RBracket) {
                let before = self.cursor.position();
                elems.push(self.expr());
                if self.cursor.eat_punct(Punct::Semi).is_none() {
                    break;
                }
                self.ensure_progress(before, "expected list element");
            }
            let end = self.expect_punct(Punct::RBracket, "expected `]` after list");
            return Expr::List {
                elems,
                span: start.cover(end),
            };
        }

        let mut elems = vec![first];
        if self.cursor.eat_punct(Punct::Comma).is_some() && !self.cursor.at_punct(Punct::RBracket) {
            let end_expr = self.expr();
            if self.cursor.at_punct(Punct::RParen) {
                let end = self.expect_punct(Punct::RParen, "expected `)` after range");
                return Expr::Range(RangeExpr {
                    start: Box::new(elems.remove(0)),
                    end: Box::new(end_expr),
                    bounds: RangeBounds::ClosedOpen,
                    span: start.cover(end),
                });
            }
            elems.push(end_expr);
            while !self.cursor.at_eof() && !self.cursor.at_punct(Punct::RBracket) {
                let before = self.cursor.position();
                if self.cursor.eat_punct(Punct::Comma).is_none() {
                    break;
                }
                if self.cursor.at_punct(Punct::RBracket) {
                    break;
                }
                elems.push(self.expr());
                self.ensure_progress(before, "expected array element");
            }
        }
        let end = self.expect_punct(Punct::RBracket, "expected `]` after list");
        Expr::Array {
            elems,
            span: start.cover(end),
        }
    }

    pub(crate) fn tuple_or_group_expr(&mut self) -> Expr {
        let start = self.expect_punct(Punct::LParen, "expected `(`");
        if self.cursor.eat_punct(Punct::RParen).is_some() {
            return Expr::Tuple {
                elems: Vec::new(),
                span: start.cover(self.previous_span()),
            };
        }
        let first = self.expr();
        if self.cursor.eat_punct(Punct::Comma).is_some() {
            if self.cursor.at_punct(Punct::RParen) {
                let end = self.expect_punct(Punct::RParen, "expected `)` after tuple");
                return Expr::Tuple {
                    elems: vec![first],
                    span: start.cover(end),
                };
            }
            let end_expr = self.expr();
            if self.cursor.at_punct(Punct::RBracket) {
                let end = self.expect_punct(Punct::RBracket, "expected `]` after range");
                return Expr::Range(RangeExpr {
                    start: Box::new(first),
                    end: Box::new(end_expr),
                    bounds: RangeBounds::OpenClosed,
                    span: start.cover(end),
                });
            }
            let mut elems = vec![first];
            elems.push(end_expr);
            while !self.cursor.at_eof() && !self.cursor.at_punct(Punct::RParen) {
                let before = self.cursor.position();
                if self.cursor.eat_punct(Punct::Comma).is_none() {
                    break;
                }
                if self.cursor.at_punct(Punct::RParen) {
                    break;
                }
                elems.push(self.expr());
                self.ensure_progress(before, "expected tuple element");
            }
            let end = self.expect_punct(Punct::RParen, "expected `)` after tuple");
            Expr::Tuple {
                elems,
                span: start.cover(end),
            }
        } else {
            self.expect_punct(Punct::RParen, "expected `)` after expression");
            first
        }
    }

    pub(crate) fn if_expr(&mut self) -> Expr {
        let start = self.expect_keyword(Keyword::If, "expected `if`");
        let condition = self.expr_before_block();
        let then_branch = self.block();
        self.expect_keyword(Keyword::Else, "expected `else` in if expression");
        let else_branch = if self.cursor.at_keyword(Keyword::If) {
            let nested = self.with_body_recursion(Expr::Error, Self::if_expr);
            Block {
                span: nested.span(),
                stmts: Vec::new(),
                final_expr: Some(Box::new(nested)),
            }
        } else {
            self.block()
        };
        Expr::If(IfExpr {
            span: start.cover(else_branch.span),
            condition: Box::new(condition),
            then_branch,
            else_branch,
        })
    }

    pub(crate) fn match_expr(&mut self) -> Expr {
        let start = self.expect_keyword(Keyword::Match, "expected `match`");
        let scrutinee = self.expr_before_block();
        let arms = self.match_arms();
        let span = arms.last().map_or(scrutinee.span(), |arm| arm.span);
        Expr::Match(MatchExpr {
            scrutinee: Box::new(scrutinee),
            arms,
            span: start.cover(span),
        })
    }

    pub(crate) fn perform_expr(&mut self) -> Expr {
        let start = self.expect_keyword(Keyword::Perform, "expected `perform`");
        if self.cursor.at_ident_like()
            && self.slice(self.cursor.peek().span) == "infer"
            && matches!(
                self.cursor.nth(1).kind,
                TokenKind::Punct(Punct::Lt | Punct::LParen)
            )
        {
            self.cursor.bump();
            let generic_args = self.generic_args();
            let args = self.arg_list();
            return Expr::Infer(InferExpr {
                generic_args,
                args,
                span: start.cover(self.previous_span()),
            });
        }
        let (effect, action) = self.effect_action_ref();
        let generic_args = self.generic_args();
        let args = self.arg_list();
        let span = start.cover(self.previous_span());
        Expr::Perform(PerformExpr {
            effect,
            action,
            generic_args,
            args,
            span,
        })
    }

    pub(crate) fn handle_expr(&mut self) -> Expr {
        let start = self.expect_keyword(Keyword::Handle, "expected `handle`");
        let body = self.with_body_recursion(Expr::Error, Self::lambda_or_pipeline);
        self.expect_keyword(Keyword::With, "expected `with` after handle body");
        let handler = self.handler_arg_expr();
        let span = start.cover(handler.span());
        Expr::Handle(HandleExpr {
            body: Box::new(body),
            handler,
            span,
        })
    }

    pub(crate) fn handler_arg_expr(&mut self) -> HandlerArg {
        if self.cursor.at_punct(Punct::LBrace) {
            return HandlerArg::Block(self.handler_block());
        }
        HandlerArg::Expr(Box::new(
            self.with_body_recursion(Expr::Error, Self::lambda_or_pipeline),
        ))
    }

    pub(crate) fn handler_expr(&mut self) -> Expr {
        let start = self.expect_keyword(Keyword::Handler, "expected `handler`");
        let block = self.handler_block();
        Expr::Handler(HandlerExpr {
            span: start.cover(block.span),
            block,
        })
    }

    pub(crate) fn handler_block(&mut self) -> HandlerBlock {
        let start = self.expect_punct(Punct::LBrace, "expected handler block");
        let mut handlers = Vec::new();
        while !self.cursor.at_eof() && !self.cursor.at_punct(Punct::RBrace) {
            handlers.push(self.handler_arm());
            self.cursor.eat_punct(Punct::Comma);
            self.cursor.eat_punct(Punct::Semi);
        }
        let end = self.expect_punct(Punct::RBrace, "expected `}` after handler block");
        HandlerBlock {
            arms: handlers,
            span: start.cover(end),
        }
    }

    pub(crate) fn handler_arm(&mut self) -> HandlerArm {
        let start = self.cursor.peek().span;
        if self.cursor.peek().kind == TokenKind::Ident
            && matches!(
                self.cursor.nth(1).kind,
                TokenKind::Punct(
                    Punct::Colon | Punct::Comma | Punct::Semi | Punct::FatArrow | Punct::RBrace
                )
            )
        {
            let name = self.name("expected dependency name");
            let (ty, value, shorthand) = if self.cursor.eat_punct(Punct::Colon).is_some() {
                let ty = self.type_expr();
                self.expect_punct(Punct::FatArrow, "expected `=>` after dependency type");
                (Some(ty), self.expr(), false)
            } else if self.cursor.eat_punct(Punct::FatArrow).is_some() {
                (None, self.expr(), false)
            } else {
                let value = Expr::Path(Path {
                    member: false,
                    segments: vec![name.clone()],
                    span: name.span,
                });
                (None, value, true)
            };
            let head = if name.text == "_" {
                match ty {
                    Some(ty) => DependencyProviderHead::Type(ty),
                    None => {
                        self.diagnostics.push(Diagnostic::syntax(
                            SyntaxDiagnosticCode::InvalidPattern,
                            name.span,
                            "a type provider requires `_: Type`",
                        ));
                        DependencyProviderHead::Named { name, ty: None }
                    }
                }
            } else {
                DependencyProviderHead::Named { name, ty }
            };
            return self.dependency_provider_arm(start, head, value, shorthand);
        }
        let before = self.cursor.position();
        let (effect, action) = self.effect_action_ref();
        let generic_args = self.generic_args();
        self.expect_punct(Punct::LParen, "expected handler pattern list");
        let patterns = self.comma_list(Punct::RParen, |this| this.pattern());
        self.expect_punct(Punct::RParen, "expected `)` after handler patterns");
        let continuation = self
            .cursor
            .eat_keyword(Keyword::As)
            .map(|_| self.name("expected continuation binding after `as`"));
        self.expect_punct(Punct::FatArrow, "expected `=>` before handler body");
        let body = if self.braced_body_is_block() {
            HandlerArmBody::Block(self.block())
        } else if self.cursor.at_keyword(Keyword::Resume) || self.cursor.at_keyword(Keyword::Finish)
        {
            HandlerArmBody::Stmt(Box::new(self.stmt()))
        } else {
            let value = self.expr();
            self.expect_punct(Punct::Semi, "expected `;` after handler arm expression");
            HandlerArmBody::Expr(Box::new(value))
        };
        let span = effect.span.cover(body.span());
        self.ensure_progress(before, "expected handler arm");
        HandlerArm {
            provider: None,
            effect,
            action,
            generic_args,
            patterns,
            continuation,
            body,
            span,
        }
    }

    fn dependency_provider_arm(
        &mut self,
        start: Span,
        provider: DependencyProviderHead,
        value: Expr,
        shorthand: bool,
    ) -> HandlerArm {
        let end = if let Some(separator) = self
            .cursor
            .eat_punct(Punct::Comma)
            .or_else(|| self.cursor.eat_punct(Punct::Semi))
        {
            separator.span
        } else if shorthand && self.cursor.at_punct(Punct::RBrace) {
            value.span()
        } else {
            self.expect_punct(Punct::Semi, "expected `,` or `;` after dependency provider")
        };
        let ty = match &provider {
            DependencyProviderHead::Type(ty) => ty.clone(),
            DependencyProviderHead::Named { ty, .. } => {
                ty.clone().unwrap_or(TypeExpr::Error(start))
            }
        };
        let (effect, action) = EffectRef::typed_injection(ty, start);
        HandlerArm {
            provider: Some(provider),
            effect,
            action,
            generic_args: Vec::new(),
            patterns: Vec::new(),
            continuation: None,
            body: HandlerArmBody::Stmt(Box::new(Stmt::Resume(ResumeStmt {
                span: value.span().cover(end),
                value: Some(value),
            }))),
            span: start.cover(end),
        }
    }

    pub(crate) fn binary_op(&self) -> Option<(BinaryOp, u8)> {
        let op = match self.cursor.peek().kind {
            TokenKind::Punct(Punct::PipePipe) => (BinaryOp::OrOr, 1),
            TokenKind::Punct(Punct::AmpAmp) => (BinaryOp::AndAnd, 2),
            TokenKind::Punct(Punct::EqEq) => (BinaryOp::EqEq, 3),
            TokenKind::Punct(Punct::BangEq) => (BinaryOp::BangEq, 3),
            TokenKind::Punct(Punct::Lt) => (BinaryOp::Lt, 4),
            TokenKind::Punct(Punct::LtEq) => (BinaryOp::LtEq, 4),
            TokenKind::Punct(Punct::Gt) => (BinaryOp::Gt, 4),
            TokenKind::Punct(Punct::GtEq) => (BinaryOp::GtEq, 4),
            TokenKind::Punct(Punct::Caret) => (BinaryOp::BitXor, 5),
            TokenKind::Punct(Punct::Plus) => (BinaryOp::Add, 6),
            TokenKind::Punct(Punct::Minus) => (BinaryOp::Sub, 6),
            TokenKind::Punct(Punct::Star) => (BinaryOp::Mul, 7),
            TokenKind::Punct(Punct::Slash) => (BinaryOp::Div, 7),
            TokenKind::Punct(Punct::Percent) => (BinaryOp::Rem, 7),
            _ => return None,
        };
        Some(op)
    }

    pub(crate) fn looks_like_name_list_angle(&self) -> bool {
        let mut idx = 1usize;
        while matches!(
            self.cursor.nth(idx).kind,
            TokenKind::Ident | TokenKind::Keyword(Keyword::Effect)
        ) {
            if matches!(
                self.cursor.nth(idx).kind,
                TokenKind::Keyword(Keyword::Effect)
            ) {
                idx += 1;
                if !self.cursor.nth(idx).kind.is_ident_like() {
                    return false;
                }
                idx += 1;
                if matches!(self.cursor.nth(idx).kind, TokenKind::Punct(Punct::Comma)) {
                    idx += 1;
                    continue;
                }
                break;
            }
            idx += 1;
            if matches!(self.cursor.nth(idx).kind, TokenKind::Punct(Punct::Tilde)) {
                idx += 1;
                if matches!(
                    self.cursor.nth(idx).kind,
                    TokenKind::Keyword(Keyword::Effect)
                ) {
                    idx += 1;
                } else {
                    while self.cursor.nth(idx).kind.is_ident_like() {
                        idx += 1;
                        while matches!(self.cursor.nth(idx).kind, TokenKind::Punct(Punct::Dot)) {
                            idx += 1;
                            if !self.cursor.nth(idx).kind.is_ident_like() {
                                return false;
                            }
                            idx += 1;
                        }
                        if matches!(self.cursor.nth(idx).kind, TokenKind::Punct(Punct::Lt)) {
                            let mut depth = 0usize;
                            loop {
                                match self.cursor.nth(idx).kind {
                                    TokenKind::Punct(Punct::Lt) => depth += 1,
                                    TokenKind::Punct(Punct::Gt) => {
                                        depth = depth.saturating_sub(1);
                                        idx += 1;
                                        if depth == 0 {
                                            break;
                                        }
                                        continue;
                                    }
                                    TokenKind::Eof => return false,
                                    _ => {}
                                }
                                idx += 1;
                            }
                        }
                        if matches!(self.cursor.nth(idx).kind, TokenKind::Punct(Punct::Plus)) {
                            idx += 1;
                        } else {
                            break;
                        }
                    }
                }
            }
            if matches!(self.cursor.nth(idx).kind, TokenKind::Punct(Punct::Comma)) {
                idx += 1;
            } else {
                break;
            }
        }
        matches!(self.cursor.nth(idx).kind, TokenKind::Punct(Punct::Gt))
    }

    pub(crate) fn looks_like_lambda_param_list(&self) -> bool {
        let mut depth = 0usize;
        for idx in 0..96 {
            match self.cursor.nth(idx).kind {
                TokenKind::Punct(Punct::LParen) => depth += 1,
                TokenKind::Punct(Punct::RParen) => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return matches!(
                            self.cursor.nth(idx + 1).kind,
                            TokenKind::Punct(Punct::FatArrow)
                        );
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        false
    }

    pub(crate) fn bracket_group_followed_by(&self, punct: Punct) -> bool {
        let mut depth = 0usize;
        for idx in 0..96 {
            match self.cursor.nth(idx).kind {
                TokenKind::Punct(Punct::LBracket) | TokenKind::Punct(Punct::Lt) => depth += 1,
                TokenKind::Punct(Punct::RBracket) | TokenKind::Punct(Punct::Gt) => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return self.cursor.nth(idx + 1).kind == TokenKind::Punct(punct);
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        false
    }

    fn open_closed_slice_follows(&self) -> bool {
        let mut paren_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        let mut saw_comma = false;
        for idx in 0..96 {
            match self.cursor.nth(idx).kind {
                TokenKind::Punct(Punct::LParen) => paren_depth += 1,
                TokenKind::Punct(Punct::RParen) => {
                    if paren_depth == 1 && bracket_depth == 0 && brace_depth == 0 {
                        return false;
                    }
                    paren_depth = paren_depth.saturating_sub(1);
                }
                TokenKind::Punct(Punct::LBracket) => bracket_depth += 1,
                TokenKind::Punct(Punct::RBracket) => {
                    if paren_depth == 1 && bracket_depth == 0 && brace_depth == 0 {
                        return saw_comma;
                    }
                    bracket_depth = bracket_depth.saturating_sub(1);
                }
                TokenKind::Punct(Punct::LBrace) => brace_depth += 1,
                TokenKind::Punct(Punct::RBrace) => brace_depth = brace_depth.saturating_sub(1),
                TokenKind::Punct(Punct::Comma)
                    if paren_depth == 1 && bracket_depth == 0 && brace_depth == 0 =>
                {
                    saw_comma = true;
                }
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        false
    }
}

fn lambda_body_span(body: &LambdaBody) -> Span {
    match body {
        LambdaBody::Expr(expr) => expr.span(),
        LambdaBody::Block(block) => block.span,
    }
}

pub(super) fn unquote_string(text: &str) -> String {
    let text = text.strip_prefix('"').unwrap_or(text);
    let text = text.strip_suffix('"').unwrap_or(text);
    let mut decoded = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            decoded.push(ch);
            continue;
        }
        match chars.next() {
            Some('"') => decoded.push('"'),
            Some('\\') => decoded.push('\\'),
            Some('n') => decoded.push('\n'),
            Some('r') => decoded.push('\r'),
            Some('t') => decoded.push('\t'),
            Some('u') => match unicode_scalar_escape(chars.as_str()) {
                Some((scalar, rest)) => {
                    decoded.push(scalar);
                    chars = rest.chars();
                }
                None => decoded.push_str("\\u"),
            },
            Some(other) => {
                decoded.push('\\');
                decoded.push(other);
            }
            None => decoded.push('\\'),
        }
    }
    decoded
}

pub(super) fn unquote_char(text: &str) -> Option<char> {
    let inner = text.strip_prefix('\'')?.strip_suffix('\'')?;
    if let Some(escape) = inner.strip_prefix("\\u") {
        let (scalar, rest) = unicode_scalar_escape(escape)?;
        return rest.is_empty().then_some(scalar);
    }
    match inner {
        "\\n" => Some('\n'),
        "\\r" => Some('\r'),
        "\\t" => Some('\t'),
        "\\'" => Some('\''),
        "\\\\" => Some('\\'),
        _ => {
            let mut chars = inner.chars();
            let value = chars.next()?;
            chars.next().is_none().then_some(value)
        }
    }
}

fn unicode_scalar_escape(input: &str) -> Option<(char, &str)> {
    let digits = input.strip_prefix('{')?;
    let width = digits
        .bytes()
        .take(6)
        .take_while(u8::is_ascii_hexdigit)
        .count();
    let (hex, suffix) = digits.split_at(width);
    let rest = suffix.strip_prefix('}')?;
    let scalar = char::from_u32(u32::from_str_radix(hex, 16).ok()?)?;
    Some((scalar, rest))
}
