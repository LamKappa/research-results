import Candidate.Offline2087.SlopePairs
namespace Offline2087.Parametric.Code
open OnlineRTSP OnlineRTSP.Stack OnlineRTSP.Bit
variable {I : Type} {n : I → Nat} {s : I → Expr}
    {A B : I → Type} [ca : ∀ i, Codec (A i)] [cb : ∀ i, Codec (B i)]
    {x : ∀ i, A i} {y : ∀ i, B i}

/-- Store the result of a subprogram once and pass the already
computed output to the following computation. -/
theorem cached (h : Calc n s x)
    (k : ∀ {z}, Ready n z s → Calc n z x → Calc n z y) :
    Calc n s y := by
  have e := PT.pair (PT.id h.input) h
  have v := PT.id e.range
  exact e.seq (k v.fst v.snd)

theorem uniform {f : ∀ i, A i → B i} {m : I → Nat}
    (h : Apply n s f) (d : Bounded n (fun i => weight (s i))) (w : Bounded n m) :
    ∃ p : Poly, ∀ i a, Bit.width a≤m i → Bit.width (f i a)≤p.atN (n i) := by
  let J := Σ i, {v : A i // Bit.width v≤m i}
  let k := fun j : J => j.1
  let u := fun j : J => j.2.val
  let z := fun j : J => Expr.node (s (k j)) (encode (u j))
  have size : Bounded (fun j => n (k j)) (fun j => weight (z j)) := by
    apply (((d.plus w).plus (Bounded.const n 1)).reindex k).le
    intro j
    unfold z;rw [weight_node]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) j.2.property) (Nat.le_refl _)
  have t := PT.id size
  have ctx : Ready (fun j => n (k j)) z (fun j => s (k j)) := PT.fst t
  have arg : Calc (fun j => n (k j)) z u := PT.snd t
  obtain ⟨p,a⟩ := (h k u ctx arg).bound
  exact ⟨p,fun i x q => a ⟨i,x,q⟩⟩

omit cb in
theorem sequence_cost {s : I → Expr} {x : ∀ i, A i} {g : ∀ i, A i → A i}
    {trace : ∀ i, A i → List Rat} {u m : I → Nat}
    (fuel : Unary n s u) (init : Calc n s x)
    (step : Apply n s g) (record : Apply n s trace)
    (w : Bounded n m) (reach : ∀ i j, j≤u i → Bit.width (repeatN (g i) (x i) j) ≤ m i) :
    Calc n s (fun i => repeatN
      (fun r : A i × List Rat => (g i r.1,r.2++trace i r.1))
      (x i,[]) (u i)) := by
  let move (i : I) := fun r : A i × List Rat => (g i r.1,r.2++trace i r.1)
  let after (i : I) (k : Nat) := repeatN (move i) (x i,[]) k
  obtain ⟨p,h⟩ := uniform record init.input w
  have size (i : I) (k : Nat) (a : k≤u i) : (after i k).1=repeatN (g i) (x i) k ∧
      Bit.width (after i k).2≤1+k*p.atN (n i) := by
    induction k with
    | zero => exact ⟨rfl,by simp [after,repeatN,width_nil]⟩
    | succ k ih =>
      obtain ⟨e,l⟩ := ih (by omega)
      have y : Bit.width (after i k).1≤m i := by rw [e];exact reach i k (by omega)
      have v := h i _ y
      have z := width_append (after i k).2 (trace i (after i k).1)
      change g i (after i k).1=g i (repeatN (g i) (x i) k) ∧
          Bit.width ((after i k).2++trace i (after i k).1)≤_
      refine ⟨congrArg _ e,?_⟩
      rw [Nat.succ_mul]
      omega
  have poly : Bounded n (fun i => p.atN (n i)) := ⟨p,fun _ => Nat.le_refl _⟩
  have bound := (w.plus ((Bounded.const n 1).plus (fuel.bound.times poly))).plus (Bounded.const _ 1)
  have nil : Calc n s (fun _ => ([] : List Rat)) := PT.const init.input .tip
  apply fuel.loop (f:=move) (init.pair nil) bound
  · intro i j b
    obtain ⟨a,q⟩ := size i j b
    change Bit.width (after i j)≤_
    rw [←Prod.eta (after i j),width_pair,a]
    exact Nat.add_le_add (Nat.add_le_add (reach i j b)
      (Nat.le_trans q (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ b)))) (Nat.le_refl _)
  · intro J z k j _ c x
    exact ((step.pull k c).atArg x.fst).pair (x.snd.append ((record.pull k c).atArg x.fst))
end Offline2087.Parametric.Code
