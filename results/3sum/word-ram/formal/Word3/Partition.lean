import Word3.Grouped
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A disjoint partition of position mass across canonical carries,
collision scans and retained cells. It permits a different pair of
deletion sets and a different high-prefix function for each carry. -/
namespace Word3.Accounting
open Carry Grouped

abbrev Pair := ℤ × ℤ

def pairsAll (x : Instance) := keys x.A ×ˢ keys x.B

theorem mem_pairsAll {x : Instance} {p : Pair} :
    p ∈ pairsAll x ↔ p.1 ∈ keys x.A ∧ p.2 ∈ keys x.B := Finset.mem_product

def pairWeight (x : Instance) (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) (p : Pair) : ℤ :=
  mass x.A f p.1 * mass x.B g p.2

def countWeight (x : Instance) := pairWeight x (fun _ => 1) (fun _ => 1)
def valueWeight (x : Instance) := pairWeight x x.f x.g

theorem multiplicity_pos {l : ℕ} {v : Fin l → ℤ} {z : ℤ} (h : z ∈ keys v) :
    0 < mass v (fun _ => 1) z := by
  obtain ⟨i,hi⟩ := mem_keys.mp h
  apply Finset.sum_pos'
  · intro j _
    split <;> simp
  · exact ⟨i,Finset.mem_univ _,by simp [hi]⟩

theorem count_pos {x : Instance} {p : Pair} (hp : p ∈ pairsAll x) :
    0 < countWeight x p := by
  obtain ⟨h,j⟩ := mem_pairsAll.mp hp
  exact Int.mul_pos (multiplicity_pos h) (multiplicity_pos j)

variable {b n d κ h : ℕ} {x : Instance}

def good (b m : ℕ) (z : ℤ) (q : Pattern d) (p : Pair) :=
  Exact b (shifted m p.1) (shifted m p.2) (shifted (2*m) z) q

instance (b m : ℕ) (z : ℤ) (q : Pattern d) (p : Pair) : Decidable (good b m z q p) := by
  unfold good Exact
  infer_instance

def accepted (b m : ℕ) (z : ℤ) (q : Pattern d) (s : Finset Pair) (w : Pair → ℤ) : ℤ :=
  ∑ p ∈ s, if good b m z q p then w p else 0

theorem total_weight (hx : Admissible x n κ h) (hb : 0 < b) (hs : 4*n^κ < b^(d+1))
    (k : Fin x.c) (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) :
    ∑ q : Pattern d, accepted b (n^κ) (x.C k) q (pairsAll x) (pairWeight x f g)
      = joined x (x.C k) f g := by
  simp only [accepted]
  rw [Finset.sum_comm]
  unfold joined
  rw [← Finset.sum_product' (keys x.A) (keys x.B)]
  apply Finset.sum_congr rfl
  intro p hp
  have hgood : ∀ q : Pattern d, good b (n^κ) (x.C k) q p ↔
      p.1 + p.2 = x.C k ∧ q = pattern d b (shifted (n^κ) p.1) (shifted (n^κ) p.2) := by
    obtain ⟨ha,hb'⟩ := mem_pairsAll.mp hp
    obtain ⟨i,hi⟩ := mem_keys.mp ha
    obtain ⟨j,hj⟩ := mem_keys.mp hb'
    exact fun q => signed_iff hb hs (hi ▸ hx.valuesA i) (hj ▸ hx.valuesB j) (hx.valuesC k) q
  by_cases hc : p.1 + p.2 = x.C k <;> simp [hgood, hc, pairWeight]

structure Layout (H : Type) where
  dropA : ℤ → Bool
  dropB : ℤ → Bool
  high : ℤ → H

variable {H : Type} [Fintype H] [DecidableEq H]

def lane (l : Layout H) (p : Pair) : Option (Option H) :=
  if l.dropA p.1 then none
  else if l.dropB p.2 then some none
  else some (some (l.high p.1))

def bucket (l : Layout H) (s : Finset Pair) (i : Option (Option H)) :=
  s.filter (fun p => lane l p = i)

theorem partition (l : Layout H) (s : Finset Pair) (W : Pair → ℤ) :
    (∑ i : Option (Option H), ∑ p ∈ bucket l s i, W p) = ∑ p ∈ s, W p :=
  Finset.sum_fiberwise_of_maps_to (g := lane l) (fun _ _ => Finset.mem_univ _) W

/-- In the collision-free lane the exact cell can be shrunk to the
projected matches before testing the digit errors. -/
def retained (l : Layout H) (s : Finset Pair) (i : H) (pass : Pair → Bool) :=
  (bucket l s (some (some i))).filter fun p => pass p

omit [Fintype H] in
theorem retained_eq {l : Layout H} {s : Finset Pair} {pass : Pair → Bool}
    {m : ℕ} {z : ℤ} {q : Pattern d}
    (lossless : ∀ p ∈ s, good b m z q p → pass p = true)
    (i : H) (w : Pair → ℤ) :
    accepted b m z q (retained l s i pass) w =
      accepted b m z q (bucket l s (some (some i))) w := by
  simp only [accepted, retained, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases h : good b m z q p
  · simp [h, lossless p (Finset.mem_filter.mp hp).1 h]
  · simp [h]

def assembled (b m : ℕ) (z : ℤ) (q : Pattern d) (s : Finset Pair) (w : Pair → ℤ)
    (l : Layout H) (pass : Pair → Bool) :=
  accepted b m z q (bucket l s none) w +
    (accepted b m z q (bucket l s (some none)) w +
      ∑ i, accepted b m z q (retained l s i pass) w)

theorem assembled_eq {l : Layout H} {s : Finset Pair} {pass : Pair → Bool}
    {m : ℕ} {z : ℤ} {q : Pattern d} (w : Pair → ℤ)
    (lossless : ∀ p ∈ s, good b m z q p → pass p = true) :
    assembled b m z q s w l pass = accepted b m z q s w := by
  have h := partition l s (fun p => if good b m z q p then w p else 0)
  rw [Fintype.sum_option, Fintype.sum_option] at h
  unfold assembled
  simp_rw [retained_eq lossless]
  exact h

theorem full (hx : Admissible x n κ h) (hb : 0 < b) (hs : 4*n^κ < b^(d+1))
    (k : Fin x.c) (l : Pattern d → Layout H) (pass : Pattern d → Pair → Bool)
    (lossless : ∀ q, ∀ p ∈ pairsAll x, good b (n^κ) (x.C k) q p → pass q p = true)
    (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) :
    ∑ q, assembled b (n^κ) (x.C k) q (pairsAll x) (pairWeight x f g) (l q) (pass q)
       = joined x (x.C k) f g := by
  rw [← total_weight hx hb hs k]
  exact Finset.sum_congr rfl fun q _ => assembled_eq _ (lossless q)

theorem counts_weights (hx : Admissible x n κ h) (hb : 0 < b) (hs : 4*n^κ < b^(d+1))
    (k : Fin x.c) (l : Pattern d → Layout H) (pass : Pattern d → Pair → Bool)
    (lossless : ∀ q, ∀ p ∈ pairsAll x, good b (n^κ) (x.C k) q p → pass q p = true) :
    (∑ q, assembled b (n^κ) (x.C k) q (pairsAll x) (countWeight x) (l q) (pass q)) =
      ((x.pairs k).length : ℤ) ∧
    (∑ q, assembled b (n^κ) (x.C k) q (pairsAll x) (valueWeight x) (l q) (pass q)) =
      x.weighted k := by
  exact ⟨(full hx hb hs k l pass lossless _ _).trans (position_count _ _),
         (full hx hb hs k l pass lossless _ _).trans (position_weight _ _)⟩

omit [Fintype H] in
theorem left_drop (l : Layout H) (s : Finset Pair) (p : Pair) :
    p ∈ bucket l s none ↔ p ∈ s ∧ l.dropA p.1 = true := by
  simp [bucket, lane]
  split <;> simp_all

omit [Fintype H] in
theorem right_drop (l : Layout H) (s : Finset Pair) (p : Pair) :
    p ∈ bucket l s (some none) ↔ p ∈ s ∧ l.dropA p.1 = false ∧ l.dropB p.2 = true := by
  simp [bucket, lane]

omit [Fintype H] in
theorem kept (l : Layout H) (s : Finset Pair) (p : Pair) (i : H) (t : Pair → Bool) :
    p ∈ retained l s i t ↔ p ∈ s ∧ l.dropA p.1 = false ∧ l.dropB p.2 = false ∧
        l.high p.1 = i ∧ t p = true := by
  cases ha : l.dropA p.1 <;> cases hb : l.dropB p.2 <;>
    simp [retained, bucket, lane, ha, hb, and_assoc]

theorem patterns (d : ℕ) : Fintype.card (Pattern d) = 2^d := by
  simp [Pattern]

end Word3.Accounting
