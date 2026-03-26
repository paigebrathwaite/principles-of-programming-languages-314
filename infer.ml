open MicroCamlTypes

(*******************************************************************|
|**********************   Environment   ****************************|
|*******************************************************************|
| - The environment is a map that holds type information of         |
|   variables                                                       |
|*******************************************************************)
type environment = (var * typeScheme) list

exception OccursCheckException

exception UndefinedVar

type substitutions = (string * typeScheme) list

let type_variable = ref (Char.code 'a')

(* generates a new unknown type placeholder.
   returns T(string) of the generated alphabet *)
let gen_new_type () =
  let c1 = !type_variable in
  incr type_variable; T(Char.escaped (Char.chr c1))
;;

let string_of_constraints (constraints: (typeScheme * typeScheme) list) =
  List.fold_left (fun acc (l, r) -> Printf.sprintf "%s%s = %s\n" acc (string_of_type l) (string_of_type r)) "" constraints

let string_of_subs (subs: substitutions) =
  List.fold_left (fun acc (s, t) -> Printf.sprintf "%s%s: %s\n" acc s (string_of_type t)) "" subs

(* looks up the type of a variable in the typing environment *)
(* the environment is a list of (variable, type) bindings *)
(* we search from left to right, so newer bindings shadow older ones *)
let rec lookup (x : var) (env : environment) : typeScheme =
  match env with
  (* if the end of the environment is reached without finding x,
     then x was never bound, which is a type error *)
  | [] -> raise UndefinedVar

  (* otherwise, inspect the first binding in the environment *)
  | (y, t) :: ys ->
      (* if the variable names match, return the associated type *)
      if x = y then t
      (* otherwise, continue searching in the rest of the environment *)
      else lookup x ys


(*********************************************************************|
|******************   Annotate Expressions   *************************|
|*********************************************************************|
| Arguments:                                                          |
|   env -> A typing environment                                       |
|   e -> An expression that has to be annotated                       |
|*********************************************************************|
| Returns:                                                            |
|   returns an annotated expression of type aexpr that holds          |
|   type information for the given expression e.                      |
|   and the type of e                                                 |
|   and a list of typing constraints.                                 |
|*********************************************************************|
| - This method takes every expression/sub-expression in the          |
|   program and assigns some type information to it.                  |
| - This type information maybe something concrete like a TNum        |
|   or it could be a unique parameterized type(placeholder) such      |
|   as 'a.                                                            |
| - Concrete types are usually assigned when you encounter            |
|   simple literals like 10, true and "hello"                         |
| - Whereas, a random type placeholder is assigned when no            |
|   explicit information is available.                                |
| - The algorithm not only infers types of variables and              |
|   functions defined by user but also of every expression and        |
|   sub-expression since most of the inference happens from           |
|   analyzing these expressions only.                                 |
| - A constraint is a tuple of two typeSchemes. A strict equality     |
|   is being imposed on the two types.                                |
| - Constraints are generated from the expresssion being analyzed,    |
|   for e.g. for the expression ABinop(x, Add, y, t) we can constrain |
|   the types of x, y, and t to be TNum.                              |
| - In short, most of the type checking rules will be added here in   |
|   the form of constraints.                                          |
| - Further, if an expression contains sub-expressions, then          |
|   constraints need to be obtained recursively from the              |
|   subexpressions as well.                                           |
| - Lastly, constraints obtained from sub-expressions should be to    |
|   the left of the constraints obtained from the current expression  |
|   since constraints obtained from current expression holds more     |
|   information than constraints from subexpressions and also later   |
|   on we will be working with these constraints from right to left.  |
|*********************************************************************)

let rec gen (env: environment) (e: expr): aexpr * typeScheme * (typeScheme * typeScheme) list =
  match e with
  (* ------------------------- literals ------------------------- *)
  (* literals have fully known types immediately, so no constraints needed *)

  | Int n ->
      let t = TNum in
      (AInt (n, t), t, [])

  | Bool b ->
      let t = TBool in
      (ABool (b, t), t, [])

  | String s ->
      let t = TStr in
      (AString (s, t), t, [])

  (* ------------------------- identifiers ------------------------- *)
  (* variables get their type from the environment; if missing => undefined var *)

  | ID x ->
      let t = lookup x env in
      (AID (x, t), t, [])

  (* ------------------------- functions ------------------------- *)
  (* fun x -> body
     typing idea:
       - x gets a fresh placeholder type a
       - body gets some type t_body
       - the whole function gets type a -> b (where b is a fresh placeholder)
       - we constrain t_body = b so the function's output matches the body's type
  *)

  | Fun (x, body) ->
      (* generate fresh placeholder types for the parameter and return *)
      let a = gen_new_type () in
      let b = gen_new_type () in

      (* extend env with x : a while analyzing body *)
      let env' = (x, a) :: env in
      let (abody, t_body, q_body) = gen env' body in

      (* the function itself is typed as a -> b *)
      let fun_t = TFun (a, b) in

      (* add constraint that says: inferred body type must equal b *)
      (AFun (x, abody, fun_t), fun_t, q_body @ [ (t_body, b) ])

  (* ------------------------- not ------------------------- *)
  (* not e
     typing idea:
       - e must be bool
       - result is bool
  *)

  | Not u ->
      let (ae, t, q) = gen env u in
      let bool_t = TBool in
      (* constraint: t = bool *)
      (ANot (ae, bool_t), bool_t, q @ [ (t, bool_t) ])

  (* ------------------------- binary operators ------------------------- *)
  (* each operator imposes constraints on operand types and result type *)

  | Binop (op, u1, u2) ->
      (* generate types/constraints for subexpressions first *)
      let (ae1, t1, q1) = gen env u1 in
      let (ae2, t2, q2) = gen env u2 in

      begin match op with
      | Concat ->
          (* string concatenation: string ^ string -> string *)
          let t = TStr in
          (ABinop (op, ae1, ae2, t),
           t,
           q1 @ q2 @ [ (t1, TStr); (t2, TStr) ])

      | Add | Sub | Mult | Div ->
          (* arithmetic: num op num -> num *)
          let t = TNum in
          (ABinop (op, ae1, ae2, t),
           t,
           q1 @ q2 @ [ (t1, TNum); (t2, TNum) ])

      | Or | And ->
          (* boolean logic: bool op bool -> bool *)
          let t = TBool in
          (ABinop (op, ae1, ae2, t),
           t,
           q1 @ q2 @ [ (t1, TBool); (t2, TBool) ])

      | Greater | Less | GreaterEqual | LessEqual | Equal | NotEqual ->
          (* comparisons:
             - result is always bool
             - operands must have the same type
             (this allows comparing nums, bools, strings, etc., depending on language rules;
              unification will force them to match)
          *)
          let t = TBool in
          (ABinop (op, ae1, ae2, t),
           t,
           q1 @ q2 @ [ (t1, t2) ])
      end

  (* ------------------------- if ------------------------- *)
  (* if e1 then e2 else e3
     typing idea:
       - e1 must be bool
       - e2 and e3 must have the same type
       - the whole if-expression has that same type
  *)

  | If (u1, u2, u3) ->
      let (ae1, t1, q1) = gen env u1 in
      let (ae2, t2, q2) = gen env u2 in
      let (ae3, t3, q3) = gen env u3 in

      (* constraints:
         - condition is bool
         - then-branch type equals else-branch type
      *)
      let constraints = q1 @ q2 @ q3 @ [ (t1, TBool); (t2, t3) ] in
      (AIf (ae1, ae2, ae3, t2), t2, constraints)

  (* ------------------------- function application ------------------------- *)
  (* f arg
     typing idea:
       - f must have type (arg_type -> result_type)
       - arg has some type t2
       - result gets a fresh placeholder a
       - constrain: t1 = (t2 -> a)
  *)

  | FunctionCall (u1, u2) ->
      let (ae1, t1, q1) = gen env u1 in
      let (ae2, t2, q2) = gen env u2 in

      (* fresh placeholder for the return type of the call *)
      let a = gen_new_type () in

      (* constraint: function type must match argument type -> return type *)
      let constraints = q1 @ q2 @ [ (t1, TFun (t2, a)) ] in
      (AFunctionCall (ae1, ae2, a), a, constraints)

  (* ------------------------- let binding ------------------------- *)
  (* let x = e1 in e2
     typing idea:
       - infer type t1 for e1
       - extend env with x : t1 while inferring e2
       - type of whole expression is type of e2
  *)

  (* let rec f = e1 in e2
     simplified (monomorphic) recursion idea:
       - give f a fresh placeholder a first (so f can appear inside e1)
       - infer e1 under env extended with f : a, producing type t1
       - constrain a = t1 (so recursive uses match the actual inferred type)
       - then infer e2 under env extended with f : t1
  *)

  | Let (x, is_rec, u1, u2) ->
      if is_rec then
        (* let rec case *)
        let a = gen_new_type () in

        (* allow f to be used inside its own definition *)
        let env_for_u1 = (x, a) :: env in
        let (ae1, t1, q1) = gen env_for_u1 u1 in

        (* after inferring the actual type t1, use that for the body *)
        let env_for_u2 = (x, t1) :: env in
        let (ae2, t2, q2) = gen env_for_u2 u2 in

        (* constraint: initial placeholder a must equal the inferred definition type t1 *)
        let constraints = q1 @ [ (a, t1) ] @ q2 in
        (ALet (x, true, ae1, ae2, t2), t2, constraints)
      else
        (* non-recursive let case *)
        let (ae1, t1, q1) = gen env u1 in
        let env' = (x, t1) :: env in
        let (ae2, t2, q2) = gen env' u2 in
        (ALet (x, false, ae1, ae2, t2), t2, q1 @ q2)

  (* ------------------------- list cons ------------------------- *)
  (* e1 :: e2
     typing idea:
       - e2 must be a list of some element type a
       - e1 must have that same element type a
       - the result is a list of a
     so we:
       - infer t1 for e1
       - infer t2 for e2
       - create fresh placeholder a
       - add constraints: t1 = a, and t2 = a list
  *)

  | Cons (u1, u2) ->
      let (ae1, t1, q1) = gen env u1 in
      let (ae2, t2, q2) = gen env u2 in

      (* fresh placeholder for element type of the list *)
      let a = gen_new_type () in
      let list_t = TList a in

      (* constraints ensure head matches element type, tail is a list of that type *)
      let constraints = q1 @ q2 @ [ (t1, a); (t2, list_t) ] in
      (ACons (ae1, ae2, list_t), list_t, constraints)


(******************************************************************|
|**********************   Unification   ***************************|
|**********************    Algorithm    ***************************|
|******************************************************************)


(******************************************************************|
|**********************   Substitute   ****************************|
|******************************************************************|
|Arguments:                                                        |
|   t -> type in which substitutions have to be made.              |
|   (x, u) -> (type placeholder, resolved substitution)            |
|******************************************************************|
|Returns:                                                          |
|   returns a valid substitution for t if present, else t as it is.|
|******************************************************************|
|- In this method we are given a substitution rule that asks us to |
|  replace all occurrences of type placeholder x with u, in t.     |
|- We are required to apply this substitution to t recursively, so |
|  if t is a composite type that contains multiple occurrences of  |
|  x then at every position of x, a u is to be substituted.        |
*******************************************************************)
let rec substitute (u: typeScheme) (x: string) (t: typeScheme) : typeScheme =
  match t with
  | TNum | TBool | TStr -> t
  | T(c) -> if c = x then u else t
  | TFun(t1, t2) -> TFun(substitute u x t1, substitute u x t2)
  | TList (t) -> TList (substitute u x t)
;;

(******************************************************************|
|*************************    Apply    ****************************|
|******************************************************************|
| Arguments:                                                       |
|   subs -> list of substitution rules.                            |
|   t -> type in which substitutions have to be made.              |
|******************************************************************|
| Returns:                                                         |
|   returns t after all the substitutions have been made in it     |
|   given by all the substitution rules in subs.                   |
|******************************************************************|
| - Works from right to left                                       |
| - Effectively what this function does is that it uses            |
|   substitution rules generated from the unification algorithm and|
|   applies it to t. Internally it calls the substitute function   |
|   which does the actual substitution and returns the resultant   |
|   type after substitutions.                                      |
| - Substitution rules: (type placeholder, typeScheme), where we   |
|   have to replace each occurrence of the type placeholder with   |
|   the given type t.                                              |
|******************************************************************)
let apply (subs: substitutions) (t: typeScheme) : typeScheme =
  List.fold_right (fun (x, u) t -> substitute u x t) subs t
;;


(******************************************************************|
|***************************   Unify   ****************************|
|******************************************************************|
| Arguments:                                                       |
|   constraints -> list of constraints (tuple of 2 types)          |
|******************************************************************|
| Returns:                                                         |
|   returns a list of substitutions                                |
|******************************************************************|
| - The unify function takes a bunch of constraints it obtained    |
|   from the collect method and turns them into substitutions.     |
| - It is crucial to remember that these constraints are dependent |
|   on each other, therefore we have separate function unify_one   |
|   and unify.                                                     |
| - Since constraints on the right have more precedence we start   |
|   from the rightmost constraint and unify it by calling the      |
|   unify_one function. unify_one transforms the constraint to a   |
|   substitution. More details given below.                        |
| - Now these substitutions will be applied to both types of the   |
|   second rightmost constraint following which they will be       |
|   unified by again calling the unify_one function.               |
| - This process of unification(unify_one) and substitution(apply) |
|   goes on till all the constraints have been accounted for.      |
| - In the end we get a complete list of substitutions that helps  |
|   resolve types of all expressions in our program.               |
|******************************************************************)

(* occurs check: returns true iff the type variable x appears anywhere inside t *)
(* need to prevent infinite/self-referential types, like:
     a = a -> b
   which would imply an infinite type *)
let rec occurs (x : string) (t : typeScheme) : bool =
  match t with
  (* base (non-composite) types cannot contain type variables *)
  | TNum | TBool | TStr -> false

  (* a type variable contains x exactly when it is x *)
  | T y -> x = y

  (* for a function type, x occurs if it occurs in either the input or output *)
  | TFun (t1, t2) -> occurs x t1 || occurs x t2

  (* for a list type, x occurs if it occurs in the element type *)
  | TList t1 -> occurs x t1
;;

(* unify turns a list of equality constraints (t_left = t_right) into substitutions.
   substitutions are mappings like:  a := int,  b := (int -> int), etc.

   important detail:
   - we unify constraints from right to left (because later constraints tend to be "more informed")
   - after we compute a new substitution, we "compose" it into the substitutions we already had,
     so everything stays fully updated and consistent. *)
let rec unify (constraints: (typeScheme * typeScheme) list) : substitutions =
  match constraints with
  | [] ->
      (* no constraints means no substitutions needed *)
      []

  | (x, y) :: xs ->
      (* step 1: unify the rest of the constraints first (right-to-left behavior). *)
      let subs_rest = unify xs in

      (* step 2: apply the substitutions we already learned to the current pair.
         this "simplifies" x and y before we try to unify them *)
      let x' = apply subs_rest x in
      let y' = apply subs_rest y in

      (* step 3: unify this single constraint to get new substitutions s.
         unify_one returns either:
           - [] if x' and y' already match
           - or [(v, t)] / a list of substitutions if it learns something new
           - or raises if there's a type mismatch or occurs-check failure *)
      let s = unify_one x' y' in

      (* step 4: compose substitutions.
         we just learned "s", but subs_rest can still contain types that mention
         variables that s resolves

        **if we don't update subs_rest, we'd keep b := a, instead of b := int.

         so apply s to every type in subs_rest, producing subs_rest' *)
      let subs_rest' =
        List.map (fun (v, t) -> (v, apply s t)) subs_rest
      in

      (* the final substitution list is new info first, then the updated old info *)
      s @ subs_rest'

(******************************************************************|
|*************************   Unify One  ***************************|
|******************************************************************|
| Arguments:                                                       |
|   t1, t2 -> two types (one pair) that need to be unified.        |
|******************************************************************|
| Returns:                                                         |
|   returns a substitution rule for the two types if one of them   |
|   is a parameterized type else nothing.                          |
|******************************************************************|
| - A constraint is converted to a substitution here.              |
| - As mentioned several times before a substitution is nothing    |
|   but a resolution rule for a type placeholder.                  |
| - If a constraint yields multiple type resolutions then the      |
|   resolutions should be broken up into a list of constraints and |
|   be passed to the unify function.                               |
| - If both types are concrete then we need not create a new       |
|   substitution rule.                                             |
| - If the types are concrete but don't match then that indicates  |
|   a type mismatch.                                               |
|******************************************************************)

(* unify_one unifies a single pair of types (t1 = t2) and returns substitutions.
   if the pair implies multiple equalities (like for function types),
   we break it into smaller constraints and call unify on those. *)

and unify_one (t1: typeScheme) (t2: typeScheme) : substitutions =
  match t1, t2 with
  (* if both are the same concrete type, nothing to do *)
  | TNum, TNum
  | TBool, TBool
  | TStr, TStr ->
      []

  (* if they are the exact same type variable, also nothing to do *)
  | T x, T y when x = y ->
      []

  (* if both are function types, unify their parts:
       (a1 -> b1) = (a2 -> b2)
     means:
       a1 = a2  and  b1 = b2 *)
  | TFun (a1, b1), TFun (a2, b2) ->
      unify [ (a1, a2); (b1, b2) ]

  (* if both are list types, unify their element types:
       (a list) = (b list)  means  a = b *)
  | TList s1, TList s2 ->
      unify [ (s1, s2) ]

  (* if one side is a type variable, we can solve it by substitution,
     but only if it does not create an infinite type (occurs check). *)
  | T x, t
  | t, T x ->
      (* occurs check prevents:
           x := (x -> something)
         because x appears inside the type we'd assign to it. *)
      if occurs x t then
        raise OccursCheckException
      else
        [ (x, t) ]

  (* any other pairing is a type mismatch, like:
       int = bool
       int = (a -> b)
       (a list) = int
     etc. *)
  | _ ->
      raise (Failure "mismatched types")
;;


(* applies a final set of substitutions on the annotated expr *)
let rec apply_expr (subs: substitutions) (ae: aexpr): aexpr =
  match ae with
  | ABool(b, t) -> ABool(b, apply subs t)
  | AInt(n, t) -> AInt(n, apply subs t)
  | AString(s, t) -> AString(s, apply subs t)
  | AID(s, t) -> AID(s, apply subs t)
  | AFun(id, e, t) -> AFun(id, apply_expr subs e, apply subs t)
  | ANot(e, t) -> ANot(apply_expr subs e, apply subs t)
  | ABinop(op, e1, e2, t) -> ABinop(op, apply_expr subs e1, apply_expr subs e2, apply subs t)
  | AIf(e1, e2, e3, t) -> AIf(apply_expr subs e1, apply_expr subs e2, apply_expr subs e3, apply subs t)
  | AFunctionCall(fn, arg, t) -> AFunctionCall(apply_expr subs fn, apply_expr subs arg, apply subs t)
  | ALet(id, b, e1, e2, t) -> ALet(id, b, apply_expr subs e1, apply_expr subs e2, apply subs t)
  | ACons (e1, e2, t) -> ACons (apply_expr subs e1, apply_expr subs e2, apply subs t)
;;

(******************************************************************|
|**********************   Main Interface  *************************|
|******************************************************************)

(* 1. annotate expression with placeholder types and generate constraints
   2. unify types based on constraints *)
let infer (e: expr) : typeScheme =
  let env = [] in
  let ae, t, constraints = gen env e in
  (*let _ = print_string "\n"; print_string (string_of_constraints constraints) in
  let _ = print_string "\n"; print_string (string_of_aexpr ae) in *)
  let subs = unify constraints in
  (* let _ = print_string "\n"; print_string (string_of_subs subs) in *)
  (* reset the type counter after completing inference *)
  type_variable := (Char.code 'a');
  (* apply_expr subs annotated_expr *)
  apply subs t
;;
