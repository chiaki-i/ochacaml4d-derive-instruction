open Syntax
open Value

(* initial continuation : v -> t -> m -> v *)
let idc = C0

(* cons : h -> t -> t *)
let cons h t = match t with
    TNil -> Trail (h)
  | Trail (h') -> Trail (Append (h, h'))

(* apnd : t -> t -> t *)
let apnd t0 t1 = match t0 with
    TNil -> t1
  | Trail (h) -> cons h t1

(* run_h : h -> v -> t -> m -> v *)
let rec run_h h v t m = match h with
    Hold (c, s) -> app_s v c s t m
  | Append (h, h') -> run_h h v (cons h' t) m

(* run_c : c -> v -> s -> t -> m -> v *)
and run_c c v s t m = match (c, s) with
    (C0, s) -> begin match t with
        TNil ->
        begin match m with
            MNil -> v
          | MCons ((c0, s, t), m) -> run_c (CApp3 (c0)) v s t m
        end
      | Trail (h) -> run_h h v TNil m
    end
  | (COp1 (e, xs, op, vs, c), s) -> f e xs vs (COp0 (v, op, c)) s t m
  | (COp0 (v0, op, c), s) ->
    begin match (v, v0) with
        (VNum (n0), VNum (n1)) ->
        begin match op with
            Plus -> run_c c (VNum (n0 + n1)) s t m
          | Minus -> run_c c (VNum (n0 - n1)) s t m
          | Times -> run_c c (VNum (n0 * n1)) s t m
          | Divide ->
            if n1 = 0 then failwith "Division by zero"
            else run_c c (VNum (n0 / n1)) s t m
        end
      | _ -> failwith (to_string v0 ^ " or " ^ to_string v ^ " are not numbers")
    end
  | (CApp1 (c), (v1 :: v2s) :: s) -> app v v1 c (v2s :: s) t m
  | (CApp2 (c), v2s :: s) -> run_cs c ((v :: v2s) :: s) t m
  | (CApp3 (c), v2s :: s) -> app_s v c (v2s :: s) t m
  | _ -> failwith (s_to_string s)

(* run_cs : c -> s -> t -> m -> v *)
and run_cs c s t m = match (c, s) with
    (CAppS1 (e, xs, vs, c), v2s :: s) -> f e xs vs (CApp1 (c)) (v2s :: s) t m
  | (CAppS2 (e, xs, vs, c), v2s :: s) -> f e xs vs (CApp2 (c)) (v2s :: s) t m

(* f : definitional interpreter *)
(* f : e -> string list -> v list -> c -> s -> t -> m -> v *)
and f e xs vs c s t m =
  match e with
    Num (n) -> run_c c (VNum (n)) s t m
  | Var (x) -> run_c c (List.nth vs (Env.offset x xs)) s t m
  | Op (e0, op, e1) -> f e1 xs vs (COp1 (e0, xs, op, vs, c)) s t m
  | Fun (x, e) ->
    run_c c (VFun (fun v1 c' s' t' m' ->
      f_t e (x :: xs) (v1 :: vs) c' s' t' m')) s t m
  | App (e0, e2s) ->
    f_s e2s xs vs (CAppS1 (e0, xs, vs, c)) s t m
  | Shift (x, e) -> f_id e (x :: xs) (VContS (c, s, t) :: vs) [] m
  | Control (x, e) -> f_id e (x :: xs) (VContC (c, s, t) :: vs) [] m
  | Shift0 (x, e) ->
    begin match m with
        MCons ((c0, s0, t0), m0) ->
          f_t e (x :: xs) (VContS (c, s, t) :: vs) c0 s0 t0 m0
      | _ -> failwith "shift0 is used without enclosing reset"
    end
  | Control0 (x, e) ->
    begin match m with
        MCons ((c0, s0, t0), m0) ->
          f_t e (x :: xs) (VContC (c, s, t) :: vs) c0 s0 t0 m0
      | _ -> failwith "control0 is used without enclosing reset"
    end
  | Reset (e) -> f_id e xs vs [] (MCons ((c, [] :: s, t), m))

(* f_t : e -> string list -> v list -> c -> s -> t -> m -> v *)
and f_t e xs vs c s t m =
  let app_c = CApp3 (c) in
  match e with
    Num (n) -> run_c app_c (VNum (n)) s t m
  | Var (x) -> run_c app_c (List.nth vs (Env.offset x xs)) s t m
  | Op (e0, op, e1) -> f e1 xs vs (COp1 (e0, xs, op, vs, app_c)) s t m
  | Fun (x, e) ->
    begin match s with
        [] :: s -> run_c c (VFun (fun v1 c' s' t' m' ->
          f_t e (x :: xs) (v1 :: vs) c' s' t' m')) s t m
      | (v1 :: v2s') :: s -> f_t e (x :: xs) (v1 :: vs) c (v2s' :: s) t m
    end
  | App (e0, e2s) ->
    begin match s with v2s' :: s ->
      f_st e2s xs vs (CAppS1 (e0, xs, vs, c)) (v2s' :: s) t m
    end
  | Shift (x, e) -> f_id e (x :: xs) (VContS (app_c, s, t) :: vs) [] m
  | Control (x, e) -> f_id e (x :: xs) (VContC (app_c, s, t) :: vs) [] m
  | Shift0 (x, e) ->
    begin match m with
        MCons ((c0, s0, t0), m0) ->
          f_t e (x :: xs) (VContS (app_c, s, t) :: vs) c0 s0 t0 m0
      | _ -> failwith "shift0 is used without enclosing reset"
    end
  | Control0 (x, e) ->
    begin match m with
        MCons ((c0, s0, t0), m0) ->
          f_t e (x :: xs) (VContC (app_c, s, t) :: vs) c0 s0 t0 m0
      | _ -> failwith "control0 is used without enclosing reset"
    end
  | Reset (e) -> f_id e xs vs [] (MCons ((c, s, t), m))

(* f_id : e -> string list -> v list -> s -> m -> v *)
(* f_id e xs vs s m = f e xs vs idc s TNil m

   継続 c と trail t を idc / TNil に固定した特殊版（eval1b_6 / eval1b_7
   由来）。引数スタック s は f のシグネチャにそのまま残る。

   Fun ケース（eval1b_7 で導入した reset を跨ぐ Grab）は、m の非関数化前は
   先頭フレームの v2s（引数列）を直接見ていた。ここでは m のフレームが
   (c0, s0, t0) という形で s0 全体（引数スタック）を保持するので、
   その先頭要素 s0 の head が「reset の結果に適用されるべき引数列」になる。 *)
and f_id e xs vs s m =
  match e with
    Num (n) -> run_c idc (VNum (n)) s TNil m
  | Var (x) -> run_c idc (List.nth vs (Env.offset x xs)) s TNil m
  | Op (e0, op, e1) -> f e1 xs vs (COp1 (e0, xs, op, vs, idc)) s TNil m
  | Fun (x, e) ->
    begin match m with
        MCons ((c0, (v1 :: v2s) :: s0, t0), m0) ->
          f_t e (x :: xs) (v1 :: vs) c0 (v2s :: s0) t0 m0
      | MCons ((c0, [] :: s0, t0), m0) ->
        run_c c0 (VFun (fun v1 c' s' t' m' ->
                f_t e (x :: xs) (v1 :: vs) c' s' t' m')) s0 t0 m0
      | MNil ->
        run_c idc (VFun (fun v1 c' s' t' m' ->
                f_t e (x :: xs) (v1 :: vs) c' s' t' m')) s TNil m
    end
  | App (e0, e2s) ->
    f_s e2s xs vs (CAppS1 (e0, xs, vs, idc)) s TNil m
  | Shift (x, e) -> f_id e (x :: xs) (VContS (idc, s, TNil) :: vs) [] m
  | Control (x, e) -> f_id e (x :: xs) (VContC (idc, s, TNil) :: vs) [] m
  | Shift0 (x, e) ->
    begin match m with
        MCons ((c0, s0, t0), m0) ->
          f_t e (x :: xs) (VContS (idc, s, TNil) :: vs) c0 s0 t0 m0
      | _ -> failwith "shift0 is used without enclosing reset"
    end
  | Control0 (x, e) ->
    begin match m with
        MCons ((c0, s0, t0), m0) ->
          f_t e (x :: xs) (VContC (idc, s, TNil) :: vs) c0 s0 t0 m0
      | _ -> failwith "control0 is used without enclosing reset"
    end
  | Reset (e) -> f_id e xs vs [] (MCons ((idc, [] :: s, TNil), m))

(* f_s : e list -> string list -> v list -> c -> s -> t -> m -> v list *)
and f_s e2s xs vs c s t m = match e2s with
    [] -> run_cs c ([] :: s) t m
  | e :: e2s ->
    f_s e2s xs vs (CAppS2 (e, xs, vs, c)) s t m

(* f_st : e list -> string list -> v list -> c -> s -> t -> m -> v list *)
and f_st e2s xs vs c (v2s' :: s) t m = match e2s with
    [] -> run_cs c (v2s' :: s) t m
  | e :: e2s ->
    f_st e2s xs vs (CAppS2 (e, xs, vs, c)) (v2s' :: s) t m

(* app : v -> v -> c -> s -> t -> m -> v *)
and app v0 v1 c s t m =
  match v0 with
    VFun (f) -> f v1 c s t m
  | VContS (c', s', t') -> run_c c' v1 s' t' (MCons ((c, s, t), m))
  | VContC (c', s', t') -> run_c c' v1 s' (apnd t' (cons (Hold (c, s)) t)) m
  | _ -> failwith (to_string v0
                   ^ " is not a function; it can't be applied.")

(* app_s : v -> v list -> c -> s -> t -> m -> v *)
and app_s v0 c (v2s :: s) t m = match v2s with
    [] -> run_c c v0 s t m
  | v1 :: v2s -> app v0 v1 c (v2s :: s) t m

(* f_init : e -> v *)
let f_init expr = f expr [] [] idc [] TNil MNil
