//! Reading the text of a `@cost` declaration as a [`Bound`].
//!
//! # Why the parser lives in the frontend
//!
//! The grammar is language-neutral and `F-045` will eventually say so in a
//! cross-language specification. Until then the only thing that *writes* a
//! declaration is Python source, and reading source is this crate's job. When
//! `F-045` arrives this module moves; nothing outside it depends on where it
//! sits, because it takes a `&str` and returns a `Bound`.
//!
//! # The grammar
//!
//! ```text
//! bound  := 'O' '(' sum ')' | sum          -- an `O(...)` wrapper is optional
//! sum    := product ('+' product)*
//! product:= power (('*')? power)*          -- juxtaposition multiplies
//! power  := atom (('^' | '**') integer)?
//! atom   := integer
//!         | integer ('^' | '**') atom      -- `2^n`, an exponential
//!         | 'log' atom | 'log' '(' sum ')'
//!         | 'max' '(' sum (',' sum)* ')'
//!         | identifier
//!         | '(' sum ')'
//! ```
//!
//! Juxtaposition multiplies because `n log n` is how the quantity is written
//! everywhere outside a program, and a contract a user cannot write the
//! obvious way is a contract they will not write.
//!
//! `**` is accepted beside `^` because the declaration is a Python string in
//! Python source, and `n**2` is what a Python programmer's fingers produce.

use landav_bound::{Base, Bound, BoundError};

use crate::cost_expression_error::CostExpressionError;

/// The largest declared exponent this crate expands. See
/// [`CostExpressionError::ExponentTooLarge`].
pub const MAX_EXPONENT: u64 = 64;

/// The default base for a logarithm whose base is not written.
///
/// Any base would do - logarithms of different bases differ by a constant
/// factor and the comparator discards constant factors - so this is a
/// representation choice and not a semantic one.
const DEFAULT_LOG_BASE: u32 = 2;

/// Reads a declared bound.
///
/// # Errors
///
/// [`CostExpressionError`] when the text is not a bound this algebra can
/// represent.
pub fn parse(text: &str) -> Result<Bound, CostExpressionError> {
    let tokens = tokenise(text)?;
    let mut parser = Parser {
        tokens: &tokens,
        at: 0,
    };

    // The `O(...)` wrapper, if the whole declaration is one.
    let wrapped = parser.peek_ident_is("O") && parser.peek_at(1) == Some(&Token::LParen);
    if wrapped {
        parser.at += 2;
    }
    let bound = parser.sum()?;
    if wrapped {
        parser.expect(&Token::RParen, "`)`")?;
    }

    match parser.peek() {
        None => Ok(bound),
        Some(token) => Err(CostExpressionError::TrailingText {
            rest: token.to_string(),
        }),
    }
}

/// One lexical item.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Ident(String),
    Number(u64),
    Plus,
    Star,
    Caret,
    Comma,
    LParen,
    RParen,
}

impl std::fmt::Display for Token {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Ident(name) => write!(out, "{name}"),
            Self::Number(value) => write!(out, "{value}"),
            Self::Plus => write!(out, "+"),
            Self::Star => write!(out, "*"),
            Self::Caret => write!(out, "^"),
            Self::Comma => write!(out, ","),
            Self::LParen => write!(out, "("),
            Self::RParen => write!(out, ")"),
        }
    }
}

/// Splits the text into tokens. `**` becomes one [`Token::Caret`].
fn tokenise(text: &str) -> Result<Vec<Token>, CostExpressionError> {
    let mut out = Vec::new();
    let mut chars = text.chars().peekable();

    while let Some(character) = chars.next() {
        match character {
            whitespace if whitespace.is_whitespace() => {}
            '+' => out.push(Token::Plus),
            '^' => out.push(Token::Caret),
            ',' => out.push(Token::Comma),
            '(' => out.push(Token::LParen),
            ')' => out.push(Token::RParen),
            '*' => {
                // `**` is one exponentiation operator, not two products.
                if chars.peek() == Some(&'*') {
                    chars.next();
                    out.push(Token::Caret);
                } else {
                    out.push(Token::Star);
                }
            }
            digit if digit.is_ascii_digit() => {
                let mut written = String::from(digit);
                while chars.peek().is_some_and(char::is_ascii_digit) {
                    written.push(chars.next().unwrap_or_default());
                }
                let value = written
                    .parse()
                    .map_err(|_| CostExpressionError::NumberTooLarge {
                        found: written.clone(),
                    })?;
                out.push(Token::Number(value));
            }
            start if start.is_alphabetic() || start == '_' => {
                let mut name = String::from(start);
                while chars
                    .peek()
                    .is_some_and(|next| next.is_alphanumeric() || *next == '_')
                {
                    name.push(chars.next().unwrap_or_default());
                }
                out.push(Token::Ident(name));
            }
            other => return Err(CostExpressionError::UnexpectedCharacter { found: other }),
        }
    }

    if out.is_empty() {
        return Err(CostExpressionError::Empty);
    }
    Ok(out)
}

/// Recursive descent over the token list.
struct Parser<'a> {
    tokens: &'a [Token],
    at: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.at)
    }

    fn peek_at(&self, ahead: usize) -> Option<&Token> {
        self.tokens.get(self.at + ahead)
    }

    fn peek_ident_is(&self, name: &str) -> bool {
        matches!(self.peek(), Some(Token::Ident(found)) if found == name)
    }

    fn expect(&mut self, token: &Token, wanted: &'static str) -> Result<(), CostExpressionError> {
        if self.peek() == Some(token) {
            self.at += 1;
            return Ok(());
        }
        Err(CostExpressionError::Unexpected {
            wanted,
            found: self
                .peek()
                .map_or_else(|| "end of declaration".to_owned(), ToString::to_string),
        })
    }

    /// `product ('+' product)*`
    fn sum(&mut self) -> Result<Bound, CostExpressionError> {
        let mut terms = vec![self.product()?];
        while self.peek() == Some(&Token::Plus) {
            self.at += 1;
            terms.push(self.product()?);
        }
        if terms.len() == 1 {
            return Ok(terms.remove(0));
        }
        Bound::sum_checked(terms).map_err(representable)
    }

    /// `power (('*')? power)*` - juxtaposition multiplies.
    fn product(&mut self) -> Result<Bound, CostExpressionError> {
        let mut factors = vec![self.power()?];
        loop {
            if self.peek() == Some(&Token::Star) {
                self.at += 1;
                factors.push(self.power()?);
                continue;
            }
            // Juxtaposition: another factor may start here with no operator
            // between, as in `n log n`.
            match self.peek() {
                Some(Token::Ident(_) | Token::Number(_) | Token::LParen) => {
                    factors.push(self.power()?);
                }
                _ => break,
            }
        }
        if factors.len() == 1 {
            return Ok(factors.remove(0));
        }
        Bound::prod_checked(factors).map_err(representable)
    }

    /// `atom (('^' | '**') integer)?`
    fn power(&mut self) -> Result<Bound, CostExpressionError> {
        let base = self.atom()?;
        if self.peek() != Some(&Token::Caret) {
            return Ok(base);
        }
        self.at += 1;
        let exponent = match self.peek() {
            Some(Token::Number(value)) => *value,
            other => {
                return Err(CostExpressionError::Unexpected {
                    wanted: "an integer exponent",
                    found: other
                        .map_or_else(|| "end of declaration".to_owned(), ToString::to_string),
                });
            }
        };
        self.at += 1;

        if exponent > MAX_EXPONENT {
            return Err(CostExpressionError::ExponentTooLarge {
                found: exponent,
                limit: MAX_EXPONENT,
            });
        }
        if exponent == 0 {
            return Ok(Bound::one());
        }
        let copies = usize::try_from(exponent).unwrap_or(1);
        Bound::prod_checked(std::iter::repeat_n(base, copies)).map_err(representable)
    }

    fn atom(&mut self) -> Result<Bound, CostExpressionError> {
        match self.peek().cloned() {
            Some(Token::Number(value)) => {
                self.at += 1;
                // `2^n` - a literal base with a bound exponent is the
                // exponential constructor, not a repeated product.
                if self.peek() == Some(&Token::Caret)
                    && !matches!(self.peek_at(1), Some(Token::Number(_)))
                {
                    self.at += 1;
                    let exponent = self.atom()?;
                    let base = base_of(value)?;
                    return Bound::pow_checked(base, exponent).map_err(representable);
                }
                Ok(Bound::constant(value))
            }
            Some(Token::Ident(name)) if name == "log" => {
                self.at += 1;
                let argument = if self.peek() == Some(&Token::LParen) {
                    self.at += 1;
                    let inner = self.sum()?;
                    self.expect(&Token::RParen, "`)`")?;
                    inner
                } else {
                    // `log n`, with no parentheses, binds the single atom.
                    self.atom()?
                };
                let base = base_of(u64::from(DEFAULT_LOG_BASE))?;
                Bound::log_checked(base, argument).map_err(representable)
            }
            Some(Token::Ident(name)) if name == "max" => {
                self.at += 1;
                self.expect(&Token::LParen, "`(` after `max`")?;
                let mut arms = vec![self.sum()?];
                while self.peek() == Some(&Token::Comma) {
                    self.at += 1;
                    arms.push(self.sum()?);
                }
                self.expect(&Token::RParen, "`)`")?;
                if arms.len() == 1 {
                    return Ok(arms.remove(0));
                }
                Bound::max_of_checked(arms).map_err(representable)
            }
            Some(Token::Ident(name)) => {
                self.at += 1;
                Ok(Bound::var(name))
            }
            Some(Token::LParen) => {
                self.at += 1;
                let inner = self.sum()?;
                self.expect(&Token::RParen, "`)`")?;
                Ok(inner)
            }
            other => Err(CostExpressionError::Unexpected {
                wanted: "a variable, a number, `log`, `max` or `(`",
                found: other.map_or_else(
                    || "end of declaration".to_owned(),
                    |token| token.to_string(),
                ),
            }),
        }
    }
}

/// A base the algebra accepts, or the error naming what was asked for.
fn base_of(value: u64) -> Result<Base, CostExpressionError> {
    u32::try_from(value)
        .ok()
        .and_then(|narrowed| Base::new(narrowed).ok())
        .ok_or(CostExpressionError::BadBase { found: value })
}

/// Carries a [`BoundError`] out as text, so this crate's error type does not
/// have to mirror the algebra's.
fn representable(why: BoundError) -> CostExpressionError {
    CostExpressionError::NotRepresentable {
        why: why.to_string(),
    }
}
