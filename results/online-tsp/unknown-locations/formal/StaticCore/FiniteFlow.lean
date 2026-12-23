import StaticCore.Stored
import StaticCore.ScaleCapacity
namespace OnlineRTSP.Stored
open Network Join Flow

structure Reached (V E : Type) where
  flags : Table V Bool
  paths : Table V (Table E Int)

structure Layer (V E : Type) where
  amount : Nat
  current : Table E Int
  bank : Table V Bool

variable {V E : Type} [DecidableEq V] [DecidableEq E] (vs : List V) (l : List E)

def mark (r : Frontier V E) : Reached V E :=
  ⟨save vs r.seen,save vs (fun v => save l (r.path v))⟩

def reached (r : Reached V E) : Frontier V E :=
  ⟨lookup false r.flags,fun i => lookup 0 (lookup [] r.paths i)⟩

def freeze (q : FlowCut V E) : Layer V E := ⟨q.value,save l q.flow,save vs q.cut⟩
def recover (q : Layer V E) : FlowCut V E :=
  ⟨q.amount,lookup 0 q.current,lookup false q.bank⟩

theorem mark_eq (s : ∀ v, v ∈ vs) (e : ∀ i, i ∈ l) (r : Frontier V E) :
    reached (mark vs l r)=r := by simp only [reached,mark,exact_table s,exact_table e]

theorem freeze_eq (s : ∀ v, v ∈ vs) (e : ∀ i, i ∈ l) (q : FlowCut V E) :
    recover (freeze vs l q)=q := by simp only [recover,freeze,exact_table e,exact_table s]

variable (p : Instance V E) (w : E → Nat) (a b : V)

def spread (f : Current E) : Nat → Reached V E → Reached V E
  | 0,r => r
  | n+1,r =>
    let u := reached r
    match l.find? (available p w f u.seen) with
    | none => r
    | some i => spread f n (mark vs l (grow p u i))

theorem spread_eq (s : ∀ v, v ∈ vs) (e : ∀ i, i ∈ l) (f : Current E)
    (n : Nat) (r : Frontier V E) :
    reached (spread vs l p w f n (mark vs l r)) = sweep p l w f n r := by
  induction n generalizing r with
  | zero => exact mark_eq vs l s e r
  | succ n ih =>
    rw [spread,sweep]
    simp only [mark_eq vs l s e]
    cases l.find? (available p w f r.seen) with
    | none => exact mark_eq vs l s e r
    | some i => exact ih _

def improve (f : Current E) : Flow.Action V E :=
  let U := reached (spread vs l p w f vs.length (mark vs l (beginSearch f a)))
  if U.seen b then .improve (U.path b) else .finished U.seen

theorem improve_eq (s : ∀ v, v ∈ vs) (e : ∀ i, i ∈ l) (f : Current E) :
    improve vs l p w a b f=augment vs p l w a b f := by
  simp only [improve,augment,spread_eq vs l p w s e]

def augmentLayer : Nat → Table E Int → Nat → Layer V E
  | 0,c,n => ⟨n,c,save vs (point a)⟩
  | k+1,c,n =>
    match improve vs l p w a b (lookup 0 c) with
    | .finished u => ⟨n,c,save vs u⟩
    | .improve f => augmentLayer k (save l f) (n+1)

theorem augmentLayer_eq (s : ∀ v, v ∈ vs) (e : ∀ i, i ∈ l) (k : Nat)
    (f : Current E) (n : Nat) :
    recover (augmentLayer vs l p w a b k (save l f) n) = exhaust vs p l w a b k f n := by
  induction k generalizing f n with
  | zero => simp only [augmentLayer,recover,exhaust,exact_table s,exact_table e]
  | succ k ih =>
    rw [augmentLayer,exhaust,exact_table e,improve_eq vs l p w a b s e]
    cases augment vs p l w a b f with
    | finished u => simp only [recover,exact_table e,exact_table s]
    | improve t => exact ih t _

def climb : Nat → Table E Nat → Layer V E
  | 0,_ => freeze vs l ⟨0,fun _ => 0,point a⟩
  | k+1,t =>
    let u := lookup 0 t
    let q := recover (climb k (save l (reduce u)))
    augmentLayer vs l p u a b (l.length+1) (save l (growFlow q.flow)) (2*q.value)

theorem climb_eq (s : ∀ v, v ∈ vs) (e : ∀ i, i ∈ l) (k : Nat) :
    recover (climb vs l p a b k (save l w))=liftAll vs p l a b k w := by
  induction k generalizing w with
  | zero => exact freeze_eq vs l s e _
  | succ k ih =>
    simp only [climb,liftAll,exact_table e,ih,augmentLayer_eq vs l p _ a b s e]

def mincut (x : E → Rat) (a b : V) : Mask V :=
  let es := names l
  let cap := scaled es (indexWeights l x)
  let u := save es cap
  let depth := digits (totalBits (lookup 0 u) es)
  (recover (climb vs es (reindex p l) a b depth u)).cut

omit [DecidableEq E] in
theorem mincut_eq (s : ∀ v, v ∈ vs) (x : E → Rat) :
    mincut vs l p x=method vs p l x := by
  have e : ∀ i, i ∈ names l := fun i => List.mem_finRange i
  funext u v
  simp only [mincut,method,bitMax,exact_table e,climb_eq vs (names l) _ _ u v s e]

def detector : Detector V E :=
  fun p l x => Cut.fromCuts vs (mincut vs l p x) p l x

omit [DecidableEq E] in
theorem detector_eq (s : ∀ v, v ∈ vs) :
    (detector vs : Detector V E)=detect vs := by
  funext problem keys x
  rw [detector,detect,mincut_eq vs keys problem s]

end OnlineRTSP.Stored
