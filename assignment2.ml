open List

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

(* print out a list of integer lists *)
let print_int_list_list lst =
  List.iter print_int_list lst

(* print out a list of string lists *)
let print_string_list_list lst =
  List.iter print_string_list lst


(***********************)
(* Problem 1: cond_dup *)
(***********************)

(* idea: traverse the list; for each x, if f x holds, cons x twice; otherwise cons it once, 
then recurse on the tail*)

let rec cond_dup l f =
  match l with
  | [] -> []
  | x :: xs ->
      if f x
      then x :: x :: cond_dup xs f
      else x :: cond_dup xs f

(**********************)
(* Problem 2: n_times *)
(**********************)

(* n_times : ('a -> 'a) * int * 'a -> 'a *)

(* 
a function that takes a triple (f, n, v) where:
	-	f : 'a -> 'a (a function that maps a value to the same type),
	-	n : int (how many times to apply f),
	-	v : 'a (the starting value),
*)

let rec n_times (f, n, v) =
  if n <= 0 then (* base case: when you’ve applied f zero or fewer times, stop and return the current value *)
    v
  else
    n_times (f, n - 1, f v) (* apply f once to v (that’s f v), decrement n, and recurse *)


(**********************)
(* Problem 3: zipwith *)
(**********************)

let zipwith f l1 l2 =
  let rec loop acc a b =
    match (a, b) with
    | (x::xs, y::ys) -> loop (f x y :: acc) xs ys
    (*
    (x :: xs, y :: ys) should match if both lists aren't empty
	  then x :: xs splits l1 into head x and tail xs, and y :: ys does the same for l2
	  compute f x y for this position, then con it onto the recursive result for the tails
    *)
    | _  -> List.rev acc (* ignore extras in the longer list, so once either list ends, return [] and stop.*)
  in
  loop [] l1 l2

(**********************)
(* Problem 4: buckets *)
(**********************)


(* Equivalence classes: for each incoming element x, insert should scan the existing buckets and puts x into the first bucket 
whose representative (we use the bucket’s head) is equivalent under p. if no such bucket exists, create [x] as a new bucket.
	- bucket order: new buckets are only ever appended at the end, which means the buckets appear in the order of the first occurrence of any element in that class.
	- element order inside a bucket: add x to the end of the matching bucket via b @ [x], so elements within a bucket stay in the order 
  they appeared in the original list.

  idea: 
	-	buckets p l folds left over the input list l, maintaining an acc of the buckets built so far.
	-	for each element x, insert x acc
	-	if there’s no matching bucket, returns [[x]] (a new bucket list).
	-	otherwise, when it finds the first bucket (head) whose representative matches (p x (List.hd b)), it appends x to b and keeps the rest unchanged.  *)

(* buckets : ('a -> 'a -> bool) -> 'a list -> 'a list list *)
let buckets p l =
  (* insert x into the first existing bucket whose representative is ~p~ to x;
     if none, make a new bucket at the end *)
  let rec insert x bucketTail =
    match bucketTail with
    | [] -> [[x]] (* no bucket fits, need a new one *)
    | bucket :: bucketTail' ->
        (* first element of the bucket should be the rep *)
        if p x (List.hd bucket) then
          (bucket @ [x]) :: bucketTail' (* append x to this bucket to keep the order *)
        else
          bucket :: insert x bucketTail' (* keep looking in the rest *)
  in
  (* build the buckets by inserting each element of l in turn *)
  (* start with acc = [] (no buckets yet), for each x in l, do acc <- insert x acc, and when the input is empty, return acc *)

  let rec build acc xs =
    match xs with
    | [] -> acc
    | x :: tl -> build (insert x acc) tl
  in
  build [] l


(**************************)
(* Problem 5: fib_tailrec *)
(**************************)

let fib_tailrec n =
  0

(* fib_tailrec : int -> int *)
let fib_tailrec n =
  let rec helper k a b =
    (* two accumulators: a = F(k), b = F(k+1) *)
    if k = 0 then a (* base case, a should be the answer at this point *)
    else helper (k - 1) b (a + b)
    (* one step forward in the sequence while one step down in k:
        F(k-1) = F(k+1) - F(k)
        F(k)   = F(k)
        F(k+1) = F(k) + F(k+1)
    so the new a is old b, and the new b is a + b *)
  in
  helper n 0 1 (* initialize a = F(0) = 0 and b = F(1) = 1 *)
 
(***********************)
(* Problem 6: sum_rows *)
(***********************)

(* map transforms each element of a list, and then fold_left reduces a list to a single value *)
let sum_rows (rows:int list list) : int list =
  List.map (fun row -> List.fold_left ( + ) 0 row) rows
  (* fun row: take one row, and sum its elements using list.fold_left *)

(*****************)
(* Problem 7: ap *)
(*****************)

let ap fs args =
  []

(* ap : ('a -> 'b) list -> 'a list -> 'b list *)
let ap fs args =
  List.concat (List.map (fun apply -> List.map apply args) fs)

(* list.map applies on fs onto the arguments, and then concat combines them together once you're done w that *)

(***********************)
(* Problem 8: prefixes *)
(***********************)

(* prefixes : 'a list -> 'a list list *)
let prefixes l =
  let (_rev_pref, acc_rev) =
    List.fold_left
      (fun (rev_pref, acc) x ->
        let rev_pref' = x :: rev_pref in (* extend the current prefix  *)
        let prefix = List.rev rev_pref' in (* make the forward-order prefix *)
        (rev_pref', prefix :: acc)) (* keep it and then the newest goes to the front *)
      (* the fold’s state is (rev_pref, acc) where
      rev_pref = current prefix in reverse
      acc = list of prefixes built so far (also in reverse order)
        - for each x, build the new forward prefix with List.rev rev_pref' and cons it to acc *)
      ([], [])
      l
  in
  List.rev acc_rev (* flip it so that it goes shortest to longest *)


(***********************)
(* Problem 9: powerset *)
(***********************)

(* powerset : 'a list -> 'a list list *)
let powerset l =
  let all_subsets =
    List.fold_left
      (fun acc x ->
        (* take every subset s in acc and also include x::s *)
        let currx_subset = List.map (fun s -> x :: s) acc in
        (* For each element x in l, duplicate the current collection of subsets to keep all existing subsets acc,
	      add on the same subsets with x added to each: List.map (...) acc *)
        acc @ currx_subset) (* concat them together to get a new accum *)
      [[]] (* start with the empty subset *)
      l
  in
  List.filter (fun s -> s <> []) all_subsets  (* remove the empty subset *)

(**************************)
(* Problem 10: assoc_list *)
(**************************)

(* assoc_list : 'a list -> ('a * int) list *)
let assoc_list l =
  let get_count key alist =
    (* return some count if key is present, else none *)
    List.assoc_opt key alist
  in
  let drop_key key alist =
    (* remove the first (key, _) pair from the list, if present *)
    List.remove_assoc key alist
  in
  List.fold_left
    (fun acc x -> let count = match get_count x acc with
      | Some c -> c + 1 (* found x before, increment count *)
      | None -> 1 (* first time seeing x, start count at 1 *)
      in
      (x, count) :: drop_key x acc) (* delete the old (x, _) (if any), then put the updated (x, count) at the front *)
    []
    l

(********)
(* Done *)
(********)

let _ = print_string ("Testing your code ...\n")

let main () =
  let error_count = ref 0 in

  let cmp x y = if x < y then (-1) else if x = y then 0 else 1 in

  (* Testcases for cond_dup *)
  let _ =
    try
      assert (cond_dup [3;4;5] (fun x -> x mod 2 = 1) = [3;3;4;5;5]);
      assert (cond_dup [] (fun x -> x mod 2 = 1) = []);
      assert (cond_dup [1;2;3;4;5] (fun x -> x mod 2 = 0) = [1;2;2;3;4;4;5])
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for n_times *)
  let _ =
    try
      assert (n_times((fun x-> x+1), 50, 0) = 50);
      assert (n_times ((fun x->x+1), 0, 1) = 1);
      assert (n_times((fun x-> x+2), 50, 0) = 100)
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for zipwith *)
  let _ =
    try
      assert ([5;7] = (zipwith (+) [1;2;3] [4;5]));
      assert ([(1,5); (2,6); (3,7)] = (zipwith (fun x y -> (x,y)) [1;2;3;4] [5;6;7]))
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for buckets *)
  let _ =
    try
      assert (buckets (=) [1;2;3;4] = [[1];[2];[3];[4]]);
      assert (buckets (=) [1;2;3;4;2;3;4;3;4] = [[1];[2;2];[3;3;3];[4;4;4]]);
      assert (buckets (fun x y -> (=) (x mod 3) (y mod 3)) [1;2;3;4;5;6] = [[1;4];[2;5];[3;6]])
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for fib_tailrec *)
  let _ =
    try
      assert (fib_tailrec 50 = 12586269025);
      assert (fib_tailrec 90 = 2880067194370816120)
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for sum_rows *)
  let _ =
    try
      assert (sum_rows [[1;2]; [3;4]] = [3; 7]);
      assert (sum_rows [[5;6;7;8;9]; [10]] = [35; 10])
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for ap *)
  let _ =
    let x = [5;6;7;3] in
    let b = [3] in
    let c = [] in
    let fs1 = [((+) 2) ; (( * ) 7)] in
    try
      assert  ([7;8;9;5;35;42;49;21] = ap fs1 x);
      assert  ([5;21] = ap fs1 b);
      assert  ([] = ap fs1 c);
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for prefixes *)
  let _ =
    try
      assert (prefixes [1;2;3;4] = [[1]; [1;2]; [1;2;3]; [1;2;3;4]]);
      assert (prefixes [] = []);
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (*sort a list of lists *)
  let sort ls =
    List.sort cmp (List.map (List.sort cmp) ls) in

  (* Testcases for powerset *)
  let _ =
    try
      (* Either including or excluding [] in the powerset is marked correct by the tester *)
      assert (sort (powerset [1;2;3]) = sort [[1]; [1; 2]; [1; 2; 3]; [1; 3]; [2]; [2; 3]; [3]] || sort (powerset [1;2;3]) = sort [[];[1]; [1; 2]; [1; 2; 3]; [1; 3]; [2]; [2; 3]; [3]]);
      assert ([] = powerset [] || [[]] = powerset [])
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in

  (* Testcases for assoc_list *)
  let _ =
    let y = ["a";"a";"b";"a"] in
    let z = [1;7;7;1;5;2;7;7] in
    let a = [true;false;false;true;false;false;false] in
    let b = [] in
    try
      assert ([("a",3);("b",1)] = List.sort cmp (assoc_list y));
      assert ([(1,2);(2,1);(5,1);(7,4)] = List.sort cmp (assoc_list z));
      assert ([(false,5);(true,2)] = List.sort cmp (assoc_list a));
      assert ([] = assoc_list b)
    with e -> (error_count := !error_count + 1; print_string ((Printexc.to_string e)^"\n")) in


  Printf.printf ("%d out of 10 programming questions passed.\n") (10 - !error_count)

let _ = main()
