open MicroCamlTypes
open Utils
open TokenTypes

(* Provided functions *)

(* Matches the next token in the list, throwing an error if it doesn't match the given token *)
let match_token (toks: token list) (tok: token) =
  match toks with
  | [] -> raise (InvalidInputException(string_of_token tok))
  | h::t when h = tok -> t
  | h::_ -> raise (InvalidInputException(
      Printf.sprintf "Expected %s from input %s, got %s"
        (string_of_token tok)
        (string_of_list string_of_token toks)
        (string_of_token h)))

(* Matches a sequence of tokens given as the second list in the order in which they appear, throwing an error if they don't match *)
let match_many (toks: token list) (to_match: token list) =
  List.fold_left match_token toks to_match

(* Return the next token in the token list as an option *)
let lookahead (toks: token list) =
  match toks with
  | [] -> None
  | h::t -> Some h

(* Return the token at the nth index in the token list as an option*)
let rec lookahead_many (toks: token list) (n: int) =
  match toks, n with
  | h::_, 0 -> Some h
  | _::t, n when n > 0 -> lookahead_many t (n-1)
  | _ -> None

(* part 2: parsing expressions *)

(* let rec parse_expr toks = raise (invalidinputexception "") *)

(* top-level parse function: always start by checking whether the expression 
   begins with a special construct (let/if/fun) or a normal expression. *)
let rec parse_expr toks =
  parse_let_if_fun_or_expr toks

(* --------------------------------------------------------- *)
(* dispatch based on first token                             *)
(* --------------------------------------------------------- *)
(* this decides which grammar rule to follow depending on the leading token.
   if the expression starts with let/if/fun, we must parse those specially.
   otherwise, it is a normal expression starting at logical-or precedence. *)
and parse_let_if_fun_or_expr toks =
  match lookahead toks with
  | Some Tok_Let -> parse_let_expr toks
  | Some Tok_If  -> parse_if_expr toks
  | Some Tok_Fun -> parse_fun_expr toks
  | _            -> parse_or_expr toks

(* --------------------------------------------------------- *)
(* let / if / fun                                             *)
(* --------------------------------------------------------- *)

(* parse a let-binding: "let [rec] x = expr in expr" *)
and parse_let_expr toks =
  (* consume 'let' keyword *)
  let toks = match_token toks Tok_Let in

  (* optionally parse 'rec' for recursive bindings *)
  let (is_rec, toks) =
    match lookahead toks with
    | Some Tok_Rec -> (true, match_token toks Tok_Rec)
    | _ -> (false, toks)
  in

  (* parse the identifier being bound *)
  let var =
    match lookahead toks with
    | Some (Tok_ID v) -> v
    | _ -> raise (InvalidInputException "expected identifier after let")
  in
  let toks = match_token toks (Tok_ID var) in

  (* parse the '=' sign and the bound expression *)
  let toks = match_token toks Tok_Equal in
  let (toks, bound_expr) = parse_expr toks in

  (* parse 'in' keyword and the body expression *)
  let toks = match_token toks Tok_In in
  let (toks, body_expr) = parse_expr toks in

  (* return ast node for let-binding *)
  (toks, Let (var, is_rec, bound_expr, body_expr))

(* parse an if-expression: "if cond then tbranch else fbranch" *)
and parse_if_expr toks =
  let toks = match_token toks Tok_If in
  let (toks, cond) = parse_expr toks in
  let toks = match_token toks Tok_Then in
  let (toks, tbranch) = parse_expr toks in
  let toks = match_token toks Tok_Else in
  let (toks, fbranch) = parse_expr toks in
  (toks, If (cond, tbranch, fbranch))

(* parse a function definition: "fun x -> expr" *)
and parse_fun_expr toks =
  let toks = match_token toks Tok_Fun in

  (* read the parameter name *)
  let param =
    match lookahead toks with
    | Some (Tok_ID v) -> v
    | _ -> raise (InvalidInputException "expected parameter in fun")
  in
  let toks = match_token toks (Tok_ID param) in

  (* parse "->" and the body expression *)
  let toks = match_token toks Tok_Arrow in
  let (toks, body) = parse_expr toks in

  (toks, Fun (param, body))

(* --------------------------------------------------------- *)
(* precedence levels                                          *)
(* --------------------------------------------------------- *)

(* the parsing below enforces operator precedence by calling sub-parsers 
   in descending order of binding strength.
   overview of precedence from lowest to highest:
   - or (||)
   - and (&&)
   - equality (=, <>)
   - relational (<, >, <=, >=)
   - additive (+, -)
   - multiplicative ( *, / )
   - concatenation (^)
   - unary (not) and then function application and primary expressions *)

and parse_or_expr toks =
  let (toks, left) = parse_and_expr toks in
  parse_or_tail left toks

(* parse additional "|| right" sequences *)
and parse_or_tail left toks =
  match lookahead toks with
  | Some Tok_Or ->
      let toks = match_token toks Tok_Or in
      let (toks, right) = parse_and_expr toks in
      (* continue chaining: left || right || next ... *)
      parse_or_tail (Binop (Or, left, right)) toks
  | _ -> (toks, left)

(* parse sequences of && expressions *)
and parse_and_expr toks =
  let (toks, left) = parse_eq_expr toks in
  parse_and_tail left toks

(* parse additional "&& right" sequences *)
and parse_and_tail left toks =
  match lookahead toks with
  | Some Tok_And ->
      let toks = match_token toks Tok_And in
      let (toks, right) = parse_eq_expr toks in
      parse_and_tail (Binop (And, left, right)) toks
  | _ -> (toks, left)

(* equality-level expressions (=, <>), lower precedence than relational ops *)
and parse_eq_expr toks =
  let (toks, left) = parse_rel_expr toks in
  parse_eq_tail left toks

(* repeated equality operators *)
and parse_eq_tail left toks =
  match lookahead toks with
  | Some Tok_Equal ->
      let toks = match_token toks Tok_Equal in
      let (toks, right) = parse_rel_expr toks in
      parse_eq_tail (Binop (Equal, left, right)) toks
  | Some Tok_NotEqual ->
      let toks = match_token toks Tok_NotEqual in
      let (toks, right) = parse_rel_expr toks in
      parse_eq_tail (Binop (NotEqual, left, right)) toks
  | _ -> (toks, left)

(* relational operators: <, >, <=, >= *)
and parse_rel_expr toks =
  let (toks, left) = parse_add_expr toks in
  parse_rel_tail left toks

(* handle multiple chained relational operators *)
and parse_rel_tail left toks =
  match lookahead toks with
  | Some Tok_Less ->
      let toks = match_token toks Tok_Less in
      let (toks, right) = parse_add_expr toks in
      parse_rel_tail (Binop (Less, left, right)) toks
  | Some Tok_Greater ->
      let toks = match_token toks Tok_Greater in
      let (toks, right) = parse_add_expr toks in
      parse_rel_tail (Binop (Greater, left, right)) toks
  | Some Tok_LessEqual ->
      let toks = match_token toks Tok_LessEqual in
      let (toks, right) = parse_add_expr toks in
      parse_rel_tail (Binop (LessEqual, left, right)) toks
  | Some Tok_GreaterEqual ->
      let toks = match_token toks Tok_GreaterEqual in
      let (toks, right) = parse_add_expr toks in
      parse_rel_tail (Binop (GreaterEqual, left, right)) toks
  | _ -> (toks, left)

(* additive operators (+, -). project spec uses a right-recursive shape here,
   so we implement them as right-associative in the ast:
   a + b + c becomes a + (b + c), matching the expected tests. *)
and parse_add_expr toks =
  (* additiveexpr -> multiplicativeexpr
                   | multiplicativeexpr (+|-) additiveexpr *)
  let (toks, left) = parse_mult_expr toks in
  match lookahead toks with
  | Some Tok_Add ->
      let toks = match_token toks Tok_Add in
      let (toks, right) = parse_add_expr toks in
      (toks, Binop (Add, left, right))
  | Some Tok_Sub ->
      let toks = match_token toks Tok_Sub in
      let (toks, right) = parse_add_expr toks in
      (toks, Binop (Sub, left, right))
  | _ ->
      (toks, left)

(* multiplicative operators ( *, /), left-associative *)
and parse_mult_expr toks =
  let (toks, left) = parse_concat_expr toks in
  parse_mult_tail left toks

and parse_mult_tail left toks =
  match lookahead toks with
  | Some Tok_Mult ->
      let toks = match_token toks Tok_Mult in
      let (toks, right) = parse_concat_expr toks in
      parse_mult_tail (Binop (Mult, left, right)) toks
  | Some Tok_Div ->
      let toks = match_token toks Tok_Div in
      let (toks, right) = parse_concat_expr toks in
      parse_mult_tail (Binop (Div, left, right)) toks
  | _ -> (toks, left)

(* string concatenation with '^', left-associative *)
and parse_concat_expr toks =
  let (toks, left) = parse_unary_expr toks in
  parse_concat_tail left toks

and parse_concat_tail left toks =
  match lookahead toks with
  | Some Tok_Concat ->
      let toks = match_token toks Tok_Concat in
      let (toks, right) = parse_unary_expr toks in
      parse_concat_tail (Binop (Concat, left, right)) toks
  | _ -> (toks, left)

(* --------------------------------------------------------- *)
(* unary and function calls                                   *)
(* --------------------------------------------------------- *)

(* unary expressions: handle 'not', otherwise delegate to call parsing *)
and parse_unary_expr toks =
  match lookahead toks with
  | Some Tok_Not ->
      let toks = match_token toks Tok_Not in
      let (toks, expr) = parse_unary_expr toks in
      (toks, Not expr)
  | _ ->
      parse_call_expr toks

(* function application is left-associative:
   "f x y" parses as ((f x) y). *)
and parse_call_expr toks =
  (* first parse the function position or initial expression *)
  let (toks, first) = parse_primary_expr toks in
  parse_call_tail first toks

and parse_call_tail func toks =
  match lookahead toks with
  (* if the next token could start a primary expression, we treat it as an arg *)
  | Some (Tok_Int _)
  | Some (Tok_Bool _)
  | Some (Tok_String _)
  | Some (Tok_ID _)
  | Some Tok_LParen ->
      let (toks, arg) = parse_primary_expr toks in
      parse_call_tail (FunctionCall (func, arg)) toks
  | _ -> (toks, func)

(* --------------------------------------------------------- *)
(* primary                                                    *)
(* --------------------------------------------------------- *)

(* primary expressions: literals, identifiers, and parenthesized exprs *)
and parse_primary_expr toks =
  match lookahead toks with
  | Some (Tok_Int n) ->
      let toks = match_token toks (Tok_Int n) in
      (toks, Int n)
  | Some (Tok_Bool b) ->
      let toks = match_token toks (Tok_Bool b) in
      (toks, Bool b)
  | Some (Tok_String s) ->
      let toks = match_token toks (Tok_String s) in
      (toks, String s)
  | Some (Tok_ID v) ->
      let toks = match_token toks (Tok_ID v) in
      (toks, ID v)
  | Some Tok_LParen ->
      (* parse "(expr)" and return the inner expression ast *)
      let toks = match_token toks Tok_LParen in
      let (toks, e) = parse_expr toks in
      let toks = match_token toks Tok_RParen in
      (toks, e)
  | _ ->
      raise (InvalidInputException "unexpected token in primary expression")