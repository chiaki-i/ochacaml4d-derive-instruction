open Syntax
open Value

(* push : v -> s -> s *)
(* 引数スタック s の中の、先頭の引数列に値を追加する *)
let push v s = match s with
    [] -> failwith "s must be ((_ :: _) :: _)"
  | fst :: rest -> (v :: fst) :: rest

(* pushmark : s -> s *)
let pushmark s = [] :: s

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

(* initial continuation : s -> t -> m -> v *)
and idc s t m = match s with (v :: []) :: s ->
    begin match t with
        TNil ->
        begin match m with
            MNil -> v
          | MCons ((c0, s, t), m) ->
            let app_c0 ((v :: v2s) :: s) t m = app_s v c0 (v2s :: s) t m in
            app_c0 (push v s) t m
        end
      | Trail (h) -> run_h h v TNil m
    end

(* f : definitional interpreter *)
(* f : e -> string list -> v list -> c -> s -> t -> m -> v *)
and f e xs vs c s t m =
  match e with
    Num (n) -> c (push (VNum (n)) s) t m
  | Var (x) -> c (push (List.nth vs (Env.offset x xs)) s) t m
  | Op (e0, op, e1) ->
    f e1 xs vs (fun s t m ->
      f e0 xs vs (fun ((v :: v0 :: rest) :: s) t m ->
        begin match (v, v0) with
            (VNum (n0), VNum (n1)) ->
            begin match op with
                Plus -> c ((VNum (n0 + n1) :: rest) :: s) t m
              | Minus -> c ((VNum (n0 - n1) :: rest) :: s) t m
              | Times -> c ((VNum (n0 * n1) :: rest) :: s) t m
              | Divide ->
                if n1 = 0 then failwith "Division by zero"
                else c ((VNum (n0 / n1) :: rest) :: s) t m
            end
          | _ -> failwith (to_string v0 ^ " or " ^ to_string v ^ " are not numbers")
        end
      ) s t m) s t m
  | Fun (x, e) ->
    c (push (VFun (fun c' ((v1 :: v2s) :: s') t' m' ->
      f_t e (x :: xs) (v1 :: vs) c' (v2s :: s') t' m')) s) t m
  | App (e0, e2s) ->
    f_s e2s xs vs (fun s t m ->
      f e0 xs vs (fun ((v :: v1 :: v2s) :: s) t m ->
        app v v1 c (v2s :: s) t m
        ) s t m) s t m
  | Shift (x, e) -> f_id e (x :: xs) (VContS (c, s, t) :: vs) [[]] m
  | Control (x, e) -> f_id e (x :: xs) (VContC (c, s, t) :: vs) [[]] m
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
  | Reset (e) -> f_id e xs vs [[]] (MCons ((c, pushmark s, t), m))

(* f_t : e -> string list -> v list -> c -> s -> t -> m -> v *)
and f_t e xs vs c s t m =
  let app_c ((v :: v2s) :: s) t m = app_s v c (v2s :: s) t m in
  match e with
    Num (n) -> app_c (push (VNum (n)) s) t m
  | Var (x) -> app_c (push (List.nth vs (Env.offset x xs)) s) t m
  | Op (e0, op, e1) ->
    f e1 xs vs (fun s t m ->
      f e0 xs vs (fun ((v :: v0 :: rest) :: s) t m ->
        begin match (v, v0) with
            (VNum (n0), VNum (n1)) ->
            begin match op with
                Plus -> app_c ((VNum (n0 + n1) :: rest) :: s) t m
              | Minus -> app_c ((VNum (n0 - n1) :: rest) :: s) t m
              | Times -> app_c ((VNum (n0 * n1) :: rest) :: s) t m
              | Divide ->
                if n1 = 0 then failwith "Division by zero"
                else app_c ((VNum (n0 / n1) :: rest) :: s) t m
            end
          | _ -> failwith (to_string v0 ^ " or " ^ to_string v ^ " are not numbers")
        end
      ) s t m) s t m
  | Fun (x, e) ->
    begin match s with
        [] :: s -> c (push (VFun (fun c' ((v1 :: v2s) :: s') t' m' ->
          f_t e (x :: xs) (v1 :: vs) c' (v2s :: s') t' m')) s) t m
      | (v1 :: v2s') :: s -> f_t e (x :: xs) (v1 :: vs) c (v2s' :: s) t m
    end
  | App (e0, e2s) ->
    begin match s with v2s' :: s ->
      f_st e2s xs vs (fun s t m ->
        f e0 xs vs (fun ((v :: v1 :: v2s) :: s) t m ->
          app v v1 c (v2s :: s) t m) s t m)
        (v2s' :: s) t m
    end
  | Shift (x, e) -> f_id e (x :: xs) (VContS (app_c, s, t) :: vs) [[]] m
  | Control (x, e) -> f_id e (x :: xs) (VContC (app_c, s, t) :: vs) [[]] m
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
  | Reset (e) -> f_id e xs vs [[]] (MCons ((c, s, t), m))

(* f_id : e -> string list -> v list -> s -> m -> v *)
(* f_id e xs vs s m = f e xs vs idc s TNil m

   継続の関数化（c がデータ型から s -> t -> m -> v という関数型に戻る）を
   反映し、run_c 経由だった呼び出しをすべて c（ここでは idc）への直接の
   関数適用に置き換えた。各ケースの形は f の対応するケースに c := idc を
   代入しただけで、eval4c の f_id から論理的な変更はない。 *)
and f_id e xs vs s m =
  match e with
    Num (n) -> idc (push (VNum (n)) s) TNil m
  | Var (x) -> idc (push (List.nth vs (Env.offset x xs)) s) TNil m
  | Op (e0, op, e1) ->
    f e1 xs vs (fun s t m ->
      f e0 xs vs (fun ((v :: v0 :: rest) :: s) t m ->
        begin match (v, v0) with
            (VNum (n0), VNum (n1)) ->
            begin match op with
                Plus -> idc ((VNum (n0 + n1) :: rest) :: s) t m
              | Minus -> idc ((VNum (n0 - n1) :: rest) :: s) t m
              | Times -> idc ((VNum (n0 * n1) :: rest) :: s) t m
              | Divide ->
                if n1 = 0 then failwith "Division by zero"
                else idc ((VNum (n0 / n1) :: rest) :: s) t m
            end
          | _ -> failwith (to_string v0 ^ " or " ^ to_string v ^ " are not numbers")
        end
      ) s t m) s TNil m
  | Fun (x, e) ->
    begin match m with
        MCons ((c0, (v1 :: v2s) :: s0, t0), m0) ->
          f_t e (x :: xs) (v1 :: vs) c0 (v2s :: s0) t0 m0
      | MCons ((c0, [] :: s0, t0), m0) ->
        c0 (push (VFun (fun c' ((v1 :: v2s) :: s') t' m' ->
                f_t e (x :: xs) (v1 :: vs) c' (v2s :: s') t' m')) s0) t0 m0
      | MNil ->
        idc (push (VFun (fun c' ((v1 :: v2s) :: s') t' m' ->
                f_t e (x :: xs) (v1 :: vs) c' (v2s :: s') t' m')) s) TNil m
    end
  | App (e0, e2s) ->
    f_s e2s xs vs (fun s t m ->
      f e0 xs vs (fun ((v :: v1 :: v2s) :: s) t m ->
        app v v1 idc (v2s :: s) t m
        ) s t m) s TNil m
  | Shift (x, e) -> f_id e (x :: xs) (VContS (idc, s, TNil) :: vs) [[]] m
  | Control (x, e) -> f_id e (x :: xs) (VContC (idc, s, TNil) :: vs) [[]] m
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
  | Reset (e) -> f_id e xs vs [[]] (MCons ((idc, pushmark s, TNil), m))

(* f_s : e list -> string list -> c -> s -> t -> m -> v list *)
and f_s e2s xs vs c s t m = match e2s with
    [] -> c (pushmark s) t m
  | e :: e2s ->
    f_s e2s xs vs (fun s t m ->
      f e xs vs (fun ((v :: v2s) :: s) t m ->
        c ((v :: v2s) :: s) t m)
      s t m) s t m

(* f_st : e list -> string list -> c -> s -> t -> m -> v list *)
and f_st e2s xs vs c (v2s' :: s) t m = match e2s with
    [] -> c (v2s' :: s) t m
  | e :: e2s ->
    f_st e2s xs vs (fun s t m ->
      f e xs vs (fun ((v :: v2s) :: s) t m ->
        c ((v :: v2s) :: s) t m)
      s t m) (v2s' :: s) t m

(* app : v -> v -> c -> s -> t -> m -> v *)
and app v0 v1 c s t m =
  match v0 with
    VFun (f) -> f c (push v1 s) t m
  | VContS (c', s', t') ->
    c' (push v1 s') t' (MCons ((c, s, t), m))
  | VContC (c', s', t') ->
    c' (push v1 s') (apnd t' (cons (Hold (c, s)) t)) m
  | _ -> failwith (to_string v0
                   ^ " is not a function; it can't be applied.")

(* app_s : v -> v list -> c -> s -> t -> m -> v *)
and app_s v0 c (v2s :: s) t m = match v2s with
    [] -> c (push v0 s) t m
  | v1 :: v2s -> app v0 v1 c (v2s :: s) t m

(* f_init : e -> v *)
let f_init expr = f expr [] [] idc [[]] TNil MNil
