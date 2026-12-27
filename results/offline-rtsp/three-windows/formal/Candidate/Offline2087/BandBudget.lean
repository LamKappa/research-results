import Candidate.Offline2087.Cuts4

namespace Offline2087.Pieces
open OnlineRTSP OnlineRTSP.Network Offer
open Tail (t₀ t₁ t₂)

def fill (i : Nat) (x : Rat) := max (left i) (min (right i) x)
theorem fill_mono (i : Nat) {x y : Rat} (k : x≤y) : fill i x ≤ fill i y := by
  unfold fill;grind

theorem single (i : Nat) (s : Slot) (h : Clean s) :
    (if s.tag=i then s.amount else 0) ≤ fill i (s.clock+s.amount)-fill i s.clock := by
  by_cases m : s.tag=i
  · subst i
    have := h.first;have := h.last;have := h.nn
    rw [ite_eq_left rfl];unfold fill;grind
  · rw [ite_eq_right m]
    have := h.nn
    have := fill_mono i (show s.clock ≤ s.clock+s.amount by grind)
    grind

theorem total {l : List Slot} {x : Rat} (i : Nat) (v : covers x l)
    (g : ∀ s ∈ l, Clean s) :
    sumOn l (fun s => if s.tag=i then s.amount else 0) ≤ fill i 1 - fill i x := by
  induction l generalizing x with
  | nil => change x=1 at v;rw [v];change (0:Rat)≤_;grind
  | cons s l ih =>
    obtain ⟨rfl,_,h⟩ := v
    have t := ih h (fun r m => g r (.tail _ m))
    have u := single i s (g s (.head _))
    change (if s.tag=i then s.amount else 0)+sumOn l (fun v => if v.tag=i then v.amount else 0) ≤ _
    grind

theorem total_cost {V : Type} {l : List Slot} {es : Graph V} {w : Edge V → Rat}
    {X : Slot → Edge V → Rat} (v : covers 0 l) (g : ∀ s ∈ l, Clean s)
    (fee : ∀ s ∈ l, pay es (X s) w ≤ s.amount) (i : Nat) (hi : i≤3) :
    pay es (group l X i) w ≤ Tax.β i := by
  have e : fill i 1-fill i 0=Tax.β i := by
    have t : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases t with rfl|rfl|rfl|rfl <;> decide +kernel
  rw [←e]
  apply Rat.le_trans _ (total i v g)
  unfold pay group
  simp only [←sum_scale]
  rw [commute es l (fun e s => (if s.tag=i then X s e else 0)*w e)]
  apply sumOn_mono
  intro s m
  by_cases b : s.tag=i
  · simp only [ite_eq_left b];exact fee s m
  · simp only [ite_eq_right b,Rat.zero_mul,all_zero];exact Rat.le_refl

end Offline2087.Pieces
