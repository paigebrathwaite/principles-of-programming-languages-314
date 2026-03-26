open TokenTypes
open String

(*type token =
  | Tok_RParen
  | Tok_LParen
  | Tok_Equal
  | Tok_NotEqual
  | Tok_Greater
  | Tok_Less
  | Tok_GreaterEqual
  | Tok_LessEqual
  | Tok_Or
  | Tok_And
  | Tok_Not
  | Tok_If
  | Tok_Then
  | Tok_Else
  | Tok_Add
  | Tok_Sub
  | Tok_Mult
  | Tok_Div
  | Tok_Concat
  | Tok_Let
  | Tok_Rec
  | Tok_In
  | Tok_Def
  | Tok_Fun
  | Tok_Arrow
  | Tok_Int of int
  | Tok_Bool of bool
  | Tok_String of string
  | Tok_ID of string
  | Tok_DoubleSemi*)


(* We provide the regular expressions that may be useful to your code *)

let re_rparen = Str.regexp ")";;
let re_lparen = Str.regexp "(";;
let re_equal = Str.regexp "=";;
let re_not_equal = Str.regexp "<>";;
let re_greater = Str.regexp ">";;
let re_less = Str.regexp "<";;
let re_greater_equal = Str.regexp ">=";;
let re_less_equal = Str.regexp "<=";;
let re_or = Str.regexp "||";;
let re_and = Str.regexp "&&";;
let re_not = Str.regexp "not";;
let re_if = Str.regexp "if";;
let re_then = Str.regexp "then";;
let re_else = Str.regexp "else";;
let re_add = Str.regexp "+";;
let re_sub = Str.regexp "-";;
let re_mult = Str.regexp "*";;
let re_div = Str.regexp "/"
let re_concat = Str.regexp "\\^";;
let re_let = Str.regexp "let";;
let re_rec = Str.regexp "rec";;
let re_in = Str.regexp "in";;
let re_def = Str.regexp "def";;
let re_fun = Str.regexp "fun";;
let re_arrow = Str.regexp "->";;
let re_pos_int = Str.regexp "[0-9]+";;
let re_neg_int = Str.regexp "(-[0-9]+)";;
let re_true = Str.regexp "true";;
let re_false = Str.regexp "false";;
let re_string = Str.regexp "\"[^\"]*\"";;
let re_id = Str.regexp "[a-zA-Z][a-zA-Z0-9]*";;
let re_double_semi = Str.regexp ";;";;
let re_whitespace = Str.regexp "[ \t\n]+";;

open TokenTypes
open String

(*type token =
  | Tok_RParen
  | Tok_LParen
  | Tok_Equal
  | Tok_NotEqual
  | Tok_Greater
  | Tok_Less
  | Tok_GreaterEqual
  | Tok_LessEqual
  | Tok_Or
  | Tok_And
  | Tok_Not
  | Tok_If
  | Tok_Then
  | Tok_Else
  | Tok_Add
  | Tok_Sub
  | Tok_Mult
  | Tok_Div
  | Tok_Concat
  | Tok_Let
  | Tok_Rec
  | Tok_In
  | Tok_Def
  | Tok_Fun
  | Tok_Arrow
  | Tok_Int of int
  | Tok_Bool of bool
  | Tok_String of string
  | Tok_ID of string
  | Tok_DoubleSemi*)


(* We provide the regular expressions that may be useful to your code *)

let re_rparen = Str.regexp ")";;
let re_lparen = Str.regexp "(";;
let re_equal = Str.regexp "=";;
let re_not_equal = Str.regexp "<>";;
let re_greater = Str.regexp ">";;
let re_less = Str.regexp "<";;
let re_greater_equal = Str.regexp ">=";;
let re_less_equal = Str.regexp "<=";;
let re_or = Str.regexp "||";;
let re_and = Str.regexp "&&";;
let re_not = Str.regexp "not";;
let re_if = Str.regexp "if";;
let re_then = Str.regexp "then";;
let re_else = Str.regexp "else";;
let re_add = Str.regexp "+";;
let re_sub = Str.regexp "-";;
let re_mult = Str.regexp "*";;
let re_div = Str.regexp "/"
let re_concat = Str.regexp "\\^";;
let re_let = Str.regexp "let";;
let re_rec = Str.regexp "rec";;
let re_in = Str.regexp "in";;
let re_def = Str.regexp "def";;
let re_fun = Str.regexp "fun";;
let re_arrow = Str.regexp "->";;
let re_pos_int = Str.regexp "[0-9]+";;
let re_neg_int = Str.regexp "(-[0-9]+)";;
let re_true = Str.regexp "true";;
let re_false = Str.regexp "false";;
let re_string = Str.regexp "\"[^\"]*\"";;
let re_id = Str.regexp "[a-zA-Z][a-zA-Z0-9]*";;
let re_double_semi = Str.regexp ";;";;
let re_whitespace = Str.regexp "[ \t\n]+";;

(* Part 1: Lexer - IMPLEMENT YOUR CODE BELOW *)

(* let tokenize input = raise (InvalidInputException "") *)

let tokenize (input : string) : token list =
  let len = length input in

  (* mutually recursive helpers *)
  let rec is_letter c =
    (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
  and is_digit c =
    (c >= '0' && c <= '9')
  and is_alphanum c =
    is_letter c || is_digit c
  and lex_rest i acc =
    if i >= len then
      List.rev acc
    else
      let c = input.[i] in
      (* skip whitespace *)
      if c = ' ' || c = '\t' || c = '\n' then
        lex_rest (i + 1) acc

      (* special-case negative ints of form (-123) with no spaces *)
      else if c = '(' && i + 2 < len
           && input.[i + 1] = '-'
           && is_digit input.[i + 2]
      then
        let j = ref (i + 2) in
        while !j < len && is_digit input.[!j] do
          incr j
        done;
        if !j >= len || input.[!j] <> ')' then
          raise (InvalidInputException "Malformed negative integer literal")
        else
          let num_str = sub input (i + 1) (!j - (i + 1)) in
          (* num_str looks like "-123" *)
          let n =
            try int_of_string num_str
            with _ -> raise (InvalidInputException "Invalid integer literal")
          in
          lex_rest (!j + 1) (Tok_Int n :: acc)

        
      (* string literals : "...." with no embedded quotation mark *)
      else if c = '"' then
        let j = ref (i + 1) in
        while !j < len && input.[!j] <> '"' do
          incr j
        done;
        if !j >= len then
          raise (InvalidInputException "Unterminated string literal")
        else
          let inner = sub input (i + 1) (!j - i - 1) in
          lex_rest (!j + 1) (Tok_String inner :: acc)

      else
        (* try multi-character operators first (longest match) *)
        let handled_two_char =
          if i + 1 < len then
            match input.[i], input.[i + 1] with
            | '-', '>' -> Some (Tok_Arrow, 2)
            | ';', ';' -> Some (Tok_DoubleSemi, 2)
            | '>', '=' -> Some (Tok_GreaterEqual, 2)
            | '<', '=' -> Some (Tok_LessEqual, 2)
            | '<', '>' -> Some (Tok_NotEqual, 2)
            | '&', '&' -> Some (Tok_And, 2)
            | '|', '|' -> Some (Tok_Or, 2)
            | _ -> None
          else None
        in
        match handled_two_char with
        | Some (tok, width) ->
            lex_rest (i + width) (tok :: acc)
        | None ->
            (* identifiers / keywords *)
            if is_letter c then
              let j = ref i in
              while !j < len && is_alphanum input.[!j] do
                incr j
              done;
              let word = sub input i (!j - i) in
              let tok =
                match word with
                | "true"  -> Tok_Bool true
                | "false" -> Tok_Bool false
                | "not"   -> Tok_Not
                | "if"    -> Tok_If
                | "then"  -> Tok_Then
                | "else"  -> Tok_Else
                | "let"   -> Tok_Let
                | "rec"   -> Tok_Rec
                | "in"    -> Tok_In
                | "def"   -> Tok_Def
                | "fun"   -> Tok_Fun
                | _       -> Tok_ID word
              in
              lex_rest !j (tok :: acc)

            (* positive integers *)
            else if is_digit c then
              let j = ref i in
              while !j < len && is_digit input.[!j] do
                incr j
              done;
              let num_str = sub input i (!j - i) in
              let n =
                try int_of_string num_str
                with _ -> raise (InvalidInputException "Invalid integer literal")
              in
              lex_rest !j (Tok_Int n :: acc)

            (* single-character tokens *)
            else
              match c with
              | '(' -> lex_rest (i + 1) (Tok_LParen :: acc)
              | ')' -> lex_rest (i + 1) (Tok_RParen :: acc)
              | '=' -> lex_rest (i + 1) (Tok_Equal :: acc)
              | '>' -> lex_rest (i + 1) (Tok_Greater :: acc)
              | '<' -> lex_rest (i + 1) (Tok_Less :: acc)
              | '+' -> lex_rest (i + 1) (Tok_Add :: acc)
              | '-' -> lex_rest (i + 1) (Tok_Sub :: acc)
              | '*' -> lex_rest (i + 1) (Tok_Mult :: acc)
              | '/' -> lex_rest (i + 1) (Tok_Div :: acc)
              | '^' -> lex_rest (i + 1) (Tok_Concat :: acc)
              | _ ->
                  raise (InvalidInputException
                           ("Unexpected character: " ^ String.make 1 c))
  in
  lex_rest 0 []

