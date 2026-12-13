open Syntax
open Value

let silent = ref false


(* initial continuation : c *)
let idc = []

(* cons : h -> t -> t *)
let cons h t = match t with
    TNil -> Trail (h)
  | Trail (h') -> Trail (Append (h, h'))

(* apnd : t -> t -> t *)
let apnd t0 t1 = match t0 with
    TNil -> t1
  | Trail (h) -> cons h t1

(* push : v -> s -> s *)
(* 引数スタック s の中の、先頭の引数列に値を追加する *)
let push v s = match s with
    [] -> failwith "s must be ((_ :: _) :: _), not []"
  | fst :: rest -> (v :: fst) :: rest

(* run_h : h -> v -> t -> m -> v *)
let rec run_h h v t m = match h with
    Hold (c, s) -> run_c (([IReturn], []) :: c) (push v s) t m
  | Append (h, h') -> run_h h v (cons h' t) m

(* run_c : c -> s -> t -> m -> v *)
and run_c c s t m =
  if not !silent then print_machine c s t m;
  match (c, s) with
    ([], (v :: []) :: s) ->
    begin match t with
        TNil ->
        begin match m with
            MNil -> v
          | MCons ((c0, s, t), m) -> run_c (([IReturn], []) :: c0) (push v s) t m
        end
      | Trail (h) -> run_h h v TNil m
    end
  | ((([], vs) :: c), s) -> run_c c s t m
  (* is = instructions, vs = env, c = ret stack *)
  | ((INum (n) :: is, vs) :: c, s) ->
    run_c ((is, vs) :: c) (push (VNum (n)) s) t m
  | ((IAccess (n) :: is, vs) :: c, s) ->
    run_c ((is, vs) :: c) (push (List.nth vs n) s) t m
  | ((IOp (op) :: is, vs) :: c, s) ->
    begin match s with (v :: v0 :: rest) :: s ->
        begin match (v, v0) with
            (VNum (n0), VNum (n1)) ->
            begin match op with
                Plus -> run_c ((is, vs) :: c) ((VNum (n0 + n1) :: rest) :: s) t m
              | Minus -> run_c ((is, vs) :: c) ((VNum (n0 - n1) :: rest) :: s) t m
              | Times -> run_c ((is, vs) :: c) ((VNum (n0 * n1) :: rest) :: s) t m
              | Divide ->
                if n1 = 0 then failwith "Division by zero"
                else run_c ((is, vs) :: c) ((VNum (n0 / n1) :: rest) :: s) t m
            end
          | _ -> failwith (to_string v0 ^ " or " ^ to_string v ^ " are not numbers")
        end
      | _ -> failwith "IOp: unexpected s"
    end
  | ((ICur (is') :: is, vs) :: c, s) ->
    run_c ((is, vs) :: c) (push (VFun (is', vs)) s) t m
  | ((IGrab (is') :: [], vs) :: c, s) ->
    begin match s with
        [] :: s ->
        (* closure を作るケースを場合分けし、区切りの末尾にあたる分岐だけ
           run_c の規則を展開して、IGrab の規則に畳み込む。 *)
        begin match (c, s, t, m) with
            (* 空フレームの規則を展開 *)
            ((([], _) :: c), _, _, _) ->
            run_c ((IGrab (is') :: [], vs) :: c) ([] :: s) t m
            (* idc の m-pop と IReturn の規則を展開 *)
          | ([], [] :: _, TNil, MCons ((c0, s0, t0), m0)) ->
            run_c ((IGrab (is') :: [], vs) :: c0) s0 t0 m0
            (* idc の trail の規則、run_h、IReturn の規則を展開 *)
          | ([], [] :: _, Trail (Hold (c1, s1)), _) ->
            run_c ((IGrab (is') :: [], vs) :: c1) s1 TNil m
          | ([], [] :: _, Trail (Append (Hold (c1, s1), h')), _) ->
            run_c ((IGrab (is') :: [], vs) :: c1) s1 (Trail (h')) m
            (* run_h を 1 段展開して、trail を右結合に組み替える *)
          | ([], [] :: _, Trail (Append (Append (h0, h1), h')), _) ->
            run_c ((IGrab (is') :: [], vs) :: [])
              ([] :: s) (Trail (Append (h0, Append (h1, h')))) m
          | _ ->
            run_c c (push (VFun (is', vs)) s) t m
        end
      | (v1 :: v2s') :: s ->
        run_c ((is', (v1 :: vs)) :: c) (v2s' :: s) t m
      | _ -> failwith "IGrab: unexpected s"
    end
  | ((IGrabm (is') :: [], vs) :: c, s) ->
    begin match m with
        MCons ((c0, (v1 :: v2s) :: s0, t0), m0) ->
        run_c ((is', (v1 :: vs)) :: c0) (v2s :: s0) t0 m0
      | _ ->
        (* m の先頭の引数列が空の場合は、idc の m-pop と IReturn の規則を
           展開して、IGrab の規則に畳み込む。 *)
        begin match (c, s, t, m) with
            ([], [] :: _, TNil, MCons ((c0, [] :: s0, t0), m0)) ->
            run_c ((IGrab (is') :: [], vs) :: c0) ([] :: s0) t0 m0
          | _ ->
            run_c c (push (VFun (is', vs)) s) t m
        end
    end
  | ((IApply :: is, vs) :: c, s) ->
    begin match s with
        (VFun (is', vs') :: v1 :: v2s) :: s ->
        run_c ((is', (v1 :: vs')) :: (is, vs) :: c) (v2s :: s) t m
      | (VContS (c', s', t') :: v1 :: v2s) :: s ->
        run_c c' (push v1 s') t' (MCons (((is, vs) :: c, (v2s :: s), t), m))
      | (VContC (c', s', t') :: v1 :: v2s) :: s ->
        run_c c' (push v1 s') (apnd t' (cons (Hold ((is, vs) :: c, (v2s :: s))) t)) m
      | (v0 :: _) :: s ->
        failwith (to_string v0
          ^ " is not a function; it can't be applied.")
      | _ -> failwith "IApply: unexpected s"
    end
  | ((IAppterm :: [], vs) :: c, s) ->
    begin match s with
        (VFun (is', vs') :: v1 :: v2s) :: s ->
        run_c ((is', (v1 :: vs')) :: c) (v2s :: s) t m
      | (VContS (c', s', t') :: v1 :: v2s) :: s ->
        run_c c' (push v1 s') t' (MCons ((c, (v2s :: s), t), m))
      | (VContC (c', s', t') :: v1 :: v2s) :: s ->
        run_c c' (push v1 s') (apnd t' (cons (Hold (c, (v2s :: s))) t)) m
      | (v0 :: _) :: s ->
        failwith (to_string v0
          ^ " is not a function; it can't be applied.")
      | _ -> failwith "IApply: unexpected s"
    end
  | ((IReturn :: [], vs) :: c, s) ->
    begin match s with
        (v :: []) :: s -> run_c c (push v s) t m
      | (VFun (is', vs') :: v1 :: v2s) :: s ->
        run_c ((is', (v1 :: vs')) :: c) (v2s :: s) t m
      | (VContS (c', s', t') :: v1 :: v2s) :: s ->
        run_c c' (push v1 s') t' (MCons ((c, v2s :: s, t), m))
      | (VContC (c', s', t') :: v1 :: v2s) :: s ->
        run_c c' (push v1 s') (apnd t' (cons (Hold (c, v2s :: s)) t)) m
      | (v0 :: _) :: s ->
        failwith (to_string v0
          ^ " is not a function; it can't be applied.")
      | _ -> failwith "IReturn: unexpected s"
    end
  | ((IPushmark :: is, vs) :: c, s) ->
    run_c ((is, vs) :: c) ([] :: s) t m
  | ((IShift (i) :: is, vs) :: c, s) ->
    run_c
      ((i, VContS (((is, vs) :: c), s, t) :: vs) :: idc)
      [[]] TNil m
  | ((IControl (i) :: is, vs) :: c, s) ->
    run_c
      ((i, VContC (((is, vs) :: c), s, t) :: vs) :: idc)
      [[]] TNil m
  | ((IShift0 (i) :: is, vs) :: c, s) ->
    begin match m with
        MCons ((c0, s0, t0), m0) ->
        run_c
          ((i, VContS (((is, vs) :: c), s, t) :: vs) :: c0)
          s0 t0 m0
      | _ -> failwith "shift0 is used without enclosing reset"
    end
  | ((IControl0 (i) :: is, vs) :: c, s) ->
    begin match m with
        MCons ((c0, s0, t0), m0) ->
        run_c
          ((i, VContC (((is, vs) :: c), s, t) :: vs) :: c0)
          s0 t0 m0
      | _ -> failwith "control0 is used without enclosing reset"
    end
  | ((IReset (i) :: is, vs) :: c, s) ->
    run_c
      ((i, vs) :: idc)
      [[]] TNil (MCons ((((is, vs) :: c), s, t), m))
  | _ -> failwith "run_c: stack error"

(* f : definitional interpreter *)
(* f : e -> string list -> i list *)
let rec f e xs = match e with
    Num (n) -> [INum (n)]
  | Var (x) -> [IAccess (Env.offset x xs)]
  | Op (e0, op, e1) ->
    f e1 xs @ f e0 xs @ [IOp (op)]
  | Fun (x, e) -> [ICur (f_t e (x :: xs))]
  | App (e0, e2s) ->
    f_s e2s xs @ f e0 xs @ [IApply]
  | Shift (x, e) -> [IShift (f_id e (x :: xs))]
  | Control (x, e) -> [IControl (f_id e (x :: xs))]
  | Shift0 (x, e) -> [IShift0 (f_t e (x :: xs))]
  | Control0 (x, e) -> [IControl0 (f_t e (x :: xs))]
  | Reset (e) -> [IPushmark; IReset (f_id e xs)]

(* f_t : e -> string list -> i list *)
and f_t e xs = match e with
    Num (n) -> [INum n; IReturn]
  | Var (x) -> [IAccess (Env.offset x xs); IReturn]
  | Op (e0, op, e1) ->
    f e1 xs @ f e0 xs @ [IOp (op); IReturn]
  | Fun (x, e) -> [IGrab (f_t e (x :: xs))]
  | App (e0, e2s) ->
    f_st e2s xs @ f e0 xs @ [IAppterm]
  | Shift (x, e) -> [IShift (f_id e (x :: xs)); IReturn]
  | Control (x, e) -> [IControl (f_id e (x :: xs)); IReturn]
  | Shift0 (x, e) -> [IShift0 (f_t e (x :: xs)); IReturn]
  | Control0 (x, e) -> [IControl0 (f_t e (x :: xs)); IReturn]
  | Reset (e) -> [IReset (f_id e xs)]

(* f_id : e -> string list -> i list *)
(* f e xs の c = idc, t = TNil 特殊版。f との違いは Fun ケースだけ。 *)
and f_id e xs = match e with
    Num (n) -> [INum (n)]
  | Var (x) -> [IAccess (Env.offset x xs)]
  | Op (e0, op, e1) ->
    f e1 xs @ f e0 xs @ [IOp (op)]
  | Fun (x, e) -> [IGrabm (f_t e (x :: xs))]
  | App (e0, e2s) ->
    f_s e2s xs @ f e0 xs @ [IApply]
  | Shift (x, e) -> [IShift (f_id e (x :: xs))]
  | Control (x, e) -> [IControl (f_id e (x :: xs))]
  | Shift0 (x, e) -> [IShift0 (f_t e (x :: xs))]
  | Control0 (x, e) -> [IControl0 (f_t e (x :: xs))]
  | Reset (e) -> [IPushmark; IReset (f_id e xs)]

(* f_s : e list -> string list -> i list *)
and f_s e2s xs = match e2s with
    [] -> [IPushmark]
  | e :: e2s -> f_s e2s xs @ f e xs

(* f_st : e list -> string list -> i list *)
and f_st e2s xs = match e2s with
    [] -> []
  | e :: e2s -> f_st e2s xs @ f e xs

(* f_init : e -> v *)
let f_init expr =
  run_c ((f expr [], []) :: []) [[]] TNil MNil

