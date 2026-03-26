open Ast

exception TypeError
exception UndefinedVar
exception DivByZeroError

(* Remove shadowed bindings *)
let prune_env (env : environment) : environment =
  let binds = List.sort_uniq compare (List.map (fun (id, _) -> id) env) in
  List.map (fun e -> (e, List.assoc e env)) binds

(* Print env to stdout *)
let print_env_std (env : environment): unit =
  List.fold_left (fun _ (var, value) ->
      match value with
        | Int_Val i -> Printf.printf "- %s => %s\n" var (string_of_int i)
        | Bool_Val b -> Printf.printf "- %s => %s\n" var (string_of_bool b)
        | Closure _ -> ()) () (prune_env env)

(* Print env to string *)
let print_env_str (env : environment): string =
  List.fold_left (fun acc (var, value) ->
      match value with
        | Int_Val i -> acc ^ (Printf.sprintf "- %s => %s\n" var (string_of_int i))
        | Bool_Val b -> acc ^ (Printf.sprintf "- %s => %s\n" var (string_of_bool b))
        | Closure _ -> acc
      ) "" (prune_env env)


(***********************)
(****** Your Code ******)
(***********************)

(* helper functions for type checking and lookup *)

(* find variable value or raise UndefinedVar if not found *)
let lookup (x : string) (env : environment) : value =
  try List.assoc x env with Not_found -> raise UndefinedVar

(* convert value to int or raise TypeError *)
let as_int = function Int_Val i -> i | _ -> raise TypeError

(* convert value to bool or raise TypeError *)
let as_bool = function Bool_Val b -> b | _ -> raise TypeError

(* check if two values share same kind for type-safe assignment *)
let same_kind v1 v2 =
  match v1, v2 with
  | Int_Val _,  Int_Val _  -> true
  | Bool_Val _, Bool_Val _ -> true
  | Closure _,  Closure _  -> true
  | _ -> false



(* expression evaluation: eval_expr *)

(* 
eval_expr
- Number/True/False map directly to Int_Val/Bool_Val.  ￼
- Var looks up the current binding; if missing, UndefinedVar.  ￼
- Plus/Minus/Times/Div/Mod: evaluate left, then right (left→right order), require ints; Div/Mod by 0 raise DivByZeroError.  ￼
- Or/And/Not: evaluate to booleans only. (We evaluate both sides to keep uniform left→right error behavior as required by the spec.)  ￼
- Lt/Leq: compare ints, return Bool_Val.  ￼
- Eq: allowed on ints or bools (types must match), yields Bool_Val; otherwise TypeError.  ￼
- Fun: build a Closure capturing the current env (static scope).  ￼
- App: evaluate e1 and e2; e1 must be a Closure (env’, x, body); evaluate body in (x ↦ arg)::env’.  
*)

let rec eval_expr (e : exp) (env : environment) : value =
  match e with
  | Number n -> Int_Val n (* integer literal *)
  | True -> Bool_Val true (* boolean true *)
  | False -> Bool_Val false (* boolean false *)
  | Var x -> lookup x env (* variable lookup *)
  | Plus (a,b) ->
      let v1 = eval_expr a env in (* left-to-right evaluation *)
      let v2 = eval_expr b env in
      Int_Val (as_int v1 + as_int v2)
  | Minus (a,b) ->
      let v1 = eval_expr a env in
      let v2 = eval_expr b env in
      Int_Val (as_int v1 - as_int v2)
  | Times (a,b) ->
      let v1 = eval_expr a env in
      let v2 = eval_expr b env in
      Int_Val (as_int v1 * as_int v2)
  | Div (a,b) ->
      let v1 = eval_expr a env in
      let v2 = eval_expr b env in
      let d  = as_int v2 in
      if d = 0 then raise DivByZeroError else Int_Val (as_int v1 / d)
  | Mod (a,b) ->
      let v1 = eval_expr a env in
      let v2 = eval_expr b env in
      let d  = as_int v2 in
      if d = 0 then raise DivByZeroError else Int_Val (as_int v1 mod d)
  | Or (a,b) ->
      let v1 = eval_expr a env in
      let v2 = eval_expr b env in
      Bool_Val (as_bool v1 || as_bool v2)
  | And (a,b) ->
      let v1 = eval_expr a env in
      let v2 = eval_expr b env in
      Bool_Val (as_bool v1 && as_bool v2)
  | Not e1 ->
      let v = eval_expr e1 env in
      Bool_Val (not (as_bool v))
  | Lt (a,b) ->
      let v1 = eval_expr a env in
      let v2 = eval_expr b env in
      Bool_Val (as_int v1 < as_int v2)
  | Leq (a,b) ->
      let v1 = eval_expr a env in
      let v2 = eval_expr b env in
      Bool_Val (as_int v1 <= as_int v2)
  | Eq (a,b) ->
      let v1 = eval_expr a env in
      let v2 = eval_expr b env in
      begin match v1, v2 with (* equality only for same-type *)
      | Int_Val i1,  Int_Val i2  -> Bool_Val (i1 = i2)
      | Bool_Val b1, Bool_Val b2 -> Bool_Val (b1 = b2)
      | _ -> raise TypeError
      end
  | Fun (x, body) ->
      Closure (env, x, body) (* closure captures defining env *)
  | App (f_expr, arg_expr) ->
      let fval = eval_expr f_expr env in (* evaluate function first *)
      let argv = eval_expr arg_expr env in (* then evaluate argument *)
      begin match fval with
      | Closure (fenv, param, body) ->
          eval_expr body ((param, argv) :: fenv)  (* static scope: use closure env *)
      | _ -> raise TypeError
      end


(* eval_command *)

(* ￼
- skip returns env unchanged ￼
- comp evaluates the first command to env’, then the second under env’￼
- Declare(Int) / Declare(Bool): introduce name with Int_Val 0 or Bool_Val false
- Declare(Lambda): introduce name with identity closure Closure(env, “x”, Var “x”)  ￼
- Assg(name, e): variable must already be declared; evaluate e; types must match the existing binding; then shadow with the new value
- Cond(guard, thn, els): guard must be Bool_Val; pick branch and return resulting env ￼
- While(guard, body): guard must be Bool_Val; if true, run body and loop on the updated env; if false, return env  ￼
- For(count, body): evaluate count once to an int n; execute body exactly n times (n<=0 does nothing)￼
- general error types: division/mod by 0, DivByZeroError; Wrong types, TypeError; Missing variable, UndefinedVar; 
** evaluate subexpressions left-to-right ** ￼
*)

let rec eval_command (c : com) (env : environment) : environment =
  match c with
  | Skip -> env (* do nothing *)
  | Comp (c1, c2) -> (* sequential composition *)
      let env' = eval_command c1 env in
      eval_command c2 env'
  | Declare (Int_Type, name) -> (* int declaration with 0 default *)
      (name, Int_Val 0) :: env
  | Declare (Bool_Type, name) -> (* bool declaration with false *)
      (name, Bool_Val false) :: env
  | Declare (Lambda_Type, name) -> (* lambda declaration with identity fn *)
      (name, Closure (env, "x", Var "x")) :: env
  | Assg (name, e) -> (* assignment: must exist and match type *)
      let oldv =
        try List.assoc name env with Not_found -> raise UndefinedVar in
      let newv = eval_expr e env in
      if not (same_kind oldv newv) then raise TypeError;
      (name, newv) :: env (* shadow old binding *)
  | Cond (guard, then_c, else_c) -> (* if condition then else *)
      let gv = eval_expr guard env in
      if as_bool gv then eval_command then_c env
      else eval_command else_c env
  | While (guard, body) -> (* while loop *)
      let gv = eval_expr guard env in
      if as_bool gv then
        let env' = eval_command body env in
        eval_command (While (guard, body)) env'
      else env
  | For (count_exp, body) ->  (* for loop: run body n times *)
      let n = as_int (eval_expr count_exp env) in
      let rec loop k envk =
        if k <= 0 then envk
        else loop (k - 1) (eval_command body envk)
      in loop n env