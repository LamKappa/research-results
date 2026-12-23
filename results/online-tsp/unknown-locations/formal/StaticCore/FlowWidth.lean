import StaticCore.BitPool
namespace OnlineRTSP.Bit
open Stack Stored Flow Join Network

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def firstAdvance (p : Instance V E) (l : List E) (w : E → Nat) (f : Current E)
    (m : Frontier V E) := ((l.find? (available p w f m.seen)).map (Flow.grow p m)).getD m

theorem standStill {p : Instance V E} {l : List E} {w : E → Nat} {f : Current E}
    {m : Frontier V E} (k : Nat) (q : l.find? (available p w f m.seen)=none) :
    sweep p l w f k m=m := by
  cases k with
  | zero => rfl
  | succ k => rw [sweep,q]

theorem sweep_eq (p : Instance V E) (l : List E) (w : E → Nat) (f : Current E)
    (m : Frontier V E) (k : Nat) :
    repeatN (firstAdvance p l w f) m k=sweep p l w f k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [repeat_succ,ih,sweep,firstAdvance]
    cases q : l.find? (available p w f m.seen) with
    | none => exact standStill k q
    | some i => rfl

structure FlowCost (f : Current E) (m : Nat) : Prop where
  value : ∀ i, digits (f i).natAbs ≤ m

def PathCost (r : Frontier V E) (m : Nat) := ∀ x, FlowCost (r.path x) m

theorem step_change {f : Current E} {m : Nat} (h : FlowCost f m) (i : E)
    {d : Int} (mag : d.natAbs ≤ 1) : FlowCost (change f i d) (m+2) := by
  constructor;intro j
  have old := h.value j
  unfold change;split
  · subst j
    have c := digits_mono (Int.natAbs_add_le (f i) d)
    have := digits_pair (f i).natAbs d.natAbs
    have v := digits_mono mag
    change digits d.natAbs ≤ 1 at v
    omega
  · omega

theorem sweep_size (p : Instance V E) (l : List E) (w : E → Nat) (f : Current E)
    {m : Frontier V E} {b : Nat} (h : PathCost m b) (k : Nat) :
    PathCost (sweep p l w f k m) (b+2*k) := by
  induction k generalizing m b with
  | zero => exact h
  | succ k ih =>
    rw [sweep]
    cases l.find? (available p w f m.seen) with
    | none => exact fun x => ⟨fun i => Nat.le_trans ((h x).value i) (Nat.le_add_right ..)⟩
    | some i =>
      have v : PathCost (Flow.grow p m i) (b+2) := by
        intro x;unfold Flow.grow;dsimp only
        split
        · apply step_change (h _) i
          unfold Flow.bump;split <;> decide
        · exact ⟨fun t => Nat.le_trans ((h x).value t) (Nat.le_add_right ..)⟩
      rw [show b+2*(k+1)=b+2+2*k by omega]
      exact ih v

variable [Codec E] [Codec V]

def flowTable (vs : List V) (l : List E) (m : Frontier V E) :=
  (save vs m.seen,save vs (fun v => save l (m.path v)))

omit [DecidableEq E] in
theorem current_size {f : Current E} {k : Nat} (h : FlowCost f k) (l : List E) :
    width (save l f) ≤ footprint (width l) (4*k+5) :=
  saved_width (Nat.le_refl _) fun i _ => Nat.le_trans (iwidth _).2 (by have := h.value i;omega)

def searchSpace (v e k : Nat) := footprint v 3 + footprint v (footprint e (4*k+5))+1

omit [DecidableEq E] [DecidableEq V] in
theorem frontier_size {z : Frontier V E} {k : Nat} (h : PathCost z k)
    (vs : List V) (l : List E) :
    width (flowTable vs l z) ≤ searchSpace (width vs) (width l) k := by
  rw [flowTable,width_pair,searchSpace]
  exact Nat.add_le_add (Nat.add_le_add
    (saved_width (Nat.le_refl _) (fun _ _ => width_bool _))
    (saved_width (Nat.le_refl _) (fun v _ => current_size (h v) _))) (Nat.le_refl _)

end OnlineRTSP.Bit
