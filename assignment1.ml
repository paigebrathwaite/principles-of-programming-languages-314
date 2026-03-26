(******************************)
(*** For debugging purposes ***)
(******************************)

(* print out an integer list *)
let rec print_int_list lst =
  match lst with
  | [] -> ()
  | [x] -> print_int x; print_newline ()
  | x :: xs -> print_int x; print_string "; "; print_int_list xs

(* print out a string list *)
let rec print_string_list lst =
  match lst with
  | [] -> ()
  | [x] -> print_string x; print_newline ()
  | x :: xs -> print_string x; print_string "; "; print_string_list xs


(********************)
(* Problem 1: pow *)
(********************)

(* Write a function pow: int -> int -> int such that pow x p returns x raised to the power p. 
We assume p is non-negative, and we will not test your code for integer overflow cases. *)

let pow a b = (* define a function taking two ints and returning an int.*)

  (*the keyword in is used within a let ... in ... expression to define local bindings. 
  This construct allows you to bind a value to a name, and then use that name within a subsequent expression. *)
  let accum  = ref 1 in    (* mutable accumulator *)
  let base = ref a in    (* current base value, gets squared each step *)
  let exp  = ref b in    (* remaining exponent, gets halved each step *)

  while !exp > 0 do (* remember that ! dereferences a variable's value *)
    (* := is for changing the content of a mutable reference, while = is for checking if two values are structurally the same *)
    if (!exp mod 2) = 1 then accum := !accum * !base;  (* if exp is odd, multiply accum *)
    base := !base * !base; (* square the base *)
    exp  := !exp / 2 (* halve exp *)
  done;
  !accum  

(********************)
(* Problem 2: range *)
(********************)

let rec range num1 num2 =
  if num2 < num1 then [] (* return empty array if the second number is smaller than the first *)
  else num1 :: range (num1 + 1) num2 (* allows for you to recurse through the list via adding onto
  the head until you reach the base case, which would ret num2 as the complete list / tail and stop *)
;;

(**********************)
(* Problem 3: flatten *)
(**********************)

let rec flatten = function 

(* intended input and output should be flatten [[1;2];[4;3]] = [1;2;4;3]
the function should take in two lists within a list, and then combine it into one, idea is to make the first half
of the list into the head and then the second half into the tail and recursively add the tail into the head list 
*)

  | [] -> [] (* base case *)
  | head :: tail -> head @ flatten tail (* @ is the append (add on) operator *)
;;

  
(*****************************)
(* Problem 4: remove_stutter *)
(*****************************)

(* remove_stutter : 'a list -> 'a list *)
let remove_stutter l =
  let rec helper prev accum = function (* the idea is to keep the last element in prev and use accum to build the list in reverse *)
    | [] -> List.rev accum (* base case cause recursion but also tail recursion *)
    | x :: xs -> (* look at the next element to compare w prev then match w following cases *)
        match prev with
        | Some p when p = x -> helper prev accum xs (* same as last -> skip, only matches if there was a previous kept value p and it equals x *)
        | _ -> helper (Some x) (x :: accum) xs (* new value -> keep *)
  in
 helper None [] l
;;

(*********************)
(* Problem 5: rotate *)
(*********************)

let rotate l n =
  match l with
  | [] -> []
  | _ ->
    let len = List.length l in
    let cut = len - (n mod len) in  (* to figure out how many items will stay before the split is performed *)
    (* perform the split*)
    let left_rev = ref [] in (* collects the first cut items backwards as they're taken off *)
    let rest = ref l in (* yet to be taken off *)
    let i = ref cut in (* how many more need to get taken off *)
    while !i > 0 do (* take the head of rest, push it onto left_rev, and move rest forward, repeat *)
      match !rest with
      | [] -> i := 0
      | x :: xs ->
          left_rev := x :: !left_rev;
          rest := xs;
          decr i
    done;
    let left  = List.rev !left_rev in (* first cut items but reversed *)
    let right = !rest in (* whatever’s left after the cut items *)
    right @ left (* add them together *)

(*******************)
(* Problem 6: jump *)
(*******************)

let jump lst1 lst2 =
  let n = min (List.length lst1) (List.length lst2) in (* the list needs to be the length of the shorter of the two *)
  let array1 = ref lst1 in
  let array2 = ref lst2 in
  let accum = ref [] in (* to help build the answer in reverse yaaaayyyy *)
  for i = 0 to n - 1 do
    match !array1, !array2 with
    | head1 :: t1, head2 :: t2 ->
        (* pick index i from the given lists: even -> lst2[i], odd -> lst1[i] *)
        if (i mod 2) = 0 then 
        accum := head2 :: !accum (* so if the index is even take from the second list *)
        else accum := head1 :: !accum; (* if the index is odd take from the first list  *)
        array1 := t1; array2 := t2 (* move both lists so their heads stay at index i+1 *)
    | _ -> () (* exhaustive... *)
  done;
  List.rev !accum
;;


(******************)
(* Problem 7: nth *)
(******************)

(* the basic idea is to go through the list but keep every n-th element 
position and to put that into another list *)

let nth l n =
  let accum = ref [] in
  let pos = ref 1 in
  let cur = ref l in
  while !cur <> [] do (* <> is for looping through the entire list completely *)
    match !cur with
    | x :: xs ->
        if (!pos mod n) = 0 
        then accum := x :: !accum;  (* multiple of n, add it to the list *)
        incr pos;
        cur := xs (* advance *)
    | [] -> () (* exhaustive *)
  done;
  List.rev !accum

(*****************************************************)
(* Problem 8: Digital Roots and Additive Persistence *)
(*****************************************************)

(* digits : int -> int list
 * we assume n >= 0
 * (digits n) is the list of digits of n in the order in which they appear in n
 * e.g. (digits 31243) is [3,1,2,4,3]
 *)

let rec digitsOfInt n =
  if n < 0 then [] (* return [] if n is less than 0 *)
  else
    let rec helper accum x =
      if x >= 10
      then helper ((x mod 10) :: accum) (x / 10) (* take the last digit until you get to a single digit *)
      else x :: accum (* add on the single digit *)
    in
   helper [] n
;;

(* helper to find the sum of digits *)
let sum_digits n =
  let rec loop s x =
    if x = 0 
    then s 
    else loop (s + (x mod 10)) (x / 10) (* same as before, peel off digits and keep adding them until you get to a single one *)
  in
  loop 0 (abs n)
;;

(* idea is "how many times do I have to sum the digits until I get a single digit?" *)
let rec additivePersistence n =
  if n < 10 then 0 (* use helper to keep track until you get to a single digit *)
  else 1 + additivePersistence (sum_digits n)
;;

(* same as persistence but rets the digit instead of the count *)
let rec digitalRoot n =
  if n < 10 then n
  else digitalRoot (sum_digits n)
;;

(********)
(* Done *)
(********)

let _ = print_string ("Testing your code ...\n")

let main () =
  let error_count = ref 0 in

  (* Testcases for pow *)
  let _ =
    try
      assert (pow 3 1 = 3);
      assert (pow 3 2 = 9);
      assert (pow (-3) 3 = -27)
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for range *)
  let _ =
    try
      assert (range 2 5 = [2;3;4;5]);
      assert (range 0 0 = [0])
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for flatten *)
  let _ =
    try
      assert (flatten [[1;2];[3;4]] = [1;2;3;4]);
      assert (flatten [[1;2];[];[3;4];[]] = [1;2;3;4])
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for remove_stutter *)
  let _ =
    try
      assert (remove_stutter [1;2;2;3;1;1;1;4;4;2;2] = [1; 2; 3; 1; 4; 2]);
      assert (remove_stutter [] = []);
      assert (remove_stutter [1;1;1;1;1] = [1]);
      assert (remove_stutter [1;1;1;1;1;2] = [1;2])
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for rotate *)
  let _ =
    try
      assert (rotate ["a"; "b"; "c"; "d"; "e"; "f"; "g"; "h"] 2 = ["g"; "h"; "a"; "b"; "c"; "d"; "e"; "f"]);
      assert (rotate ["a"; "b"; "c"; "d"; "e"; "f"; "g"; "h"] 0 = ["a"; "b"; "c"; "d"; "e"; "f"; "g"; "h"]);
      assert (rotate ["a"; "b"; "c"; "d"; "e"; "f"; "g"; "h"] 7 = ["b"; "c"; "d"; "e"; "f"; "g"; "h"; "a"])
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for jump *)
  let _ =
    try
      assert (jump ["first"; "second"; "third"; "fourth"] ["fifth"; "sixth"; "seventh"; "eighth"] = ["fifth"; "second"; "seventh"; "fourth"]);
      assert (jump [1; 3; 5; 7] [0; 2; 4; 6; 8] = [0; 3; 4; 7]);
      assert (jump ["a"; "b"] ["c"] = ["c"])
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for nth *)
  let _ =
    try
      (*print_int_list (nth [1; 2; 3; 4; 5; 6; 7] 1);*)
      assert (nth [1; 2; 3; 4; 5; 6; 7] 1 = [1; 2; 3; 4; 5; 6; 7]);
      assert (nth [1; 2; 3; 4; 5; 6; 7] 2 = [2; 4; 6]);
      assert (nth [1; 2; 3; 4; 5; 6; 7] 3 = [3; 6])
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for digitsOfInt *)
  let _ =
    try
      assert (digitsOfInt 3124 = [3;1;2;4]);
      assert (digitsOfInt 352663 = [3;5;2;6;6;3]);
      assert (digitsOfInt 31243 = [3;1;2;4;3]);
      assert (digitsOfInt 23422 = [2;3;4;2;2])
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for additivePersistence *)
  let _ =
    try
      assert (additivePersistence 9876 = 2)
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for digitalRoot *)
  let _ =
    try
      assert (digitalRoot 9876 = 3)
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  Printf.printf ("%d out of 10 programming questions are correct.\n") (10 - !error_count)

let _ = main()
