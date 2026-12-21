import Word3.LinkEnumeration

/-! Actual ordinals of the nonzero masks, interval origins, offset
indices and tags. The unit of reuse is a pass on all input rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}

theorem positive_batches (h : Certified p b) : 0 < b.batches := by
  obtain ⟨i,_⟩ := (h.first 0).exists
  exact Nat.zero_lt_of_lt i.isLt

theorem move_series {j z : X → ℕ} (w : Width C n) (hj : ∀ x, j x ≤ n x)
    (read : NatFast C j) (hz : NatFast C z) :
    Series C (N:=n) (fun x => moveAt (hj x) (z x)) := by
  constructor
  intro Y E π e i hi
  apply Ram.Static.decode ZMod.val (ZMod.val_injective _)
  have v := ((e.nat hz).add (NatFast.const E 1)).fixedDigit hi
    ((e.length w.short).of_le (fun y => (i y).isLt.le)) 2 (by decide)
  apply (NatFast.ite (P:=fun y => (i y).val < j (π y))
    (hi.lt (e.nat read)) v (NatFast.const E 0)).change
  intro y
  by_cases ht : (i y).val < j (π y)
  · simp [moveAt,flip,splice,ht,bitString,ZMod.val_natCast]
  · simp [moveAt,flip,splice,ht]

section
variable {d a j : ℕ} (hb : 0 < b.batches)

def passAt (hb : 0 < b.batches) (d a : ℕ) :=
  splitRow (expandDigit (A:=ZMod 2) Fintype.card_pos d)
    (splitRow (expandDigit (A:=Fin b.batches) (by rw [Fintype.card_fin];exact hb) a)
      (expandDigit (A:=Tag k) Fintype.card_pos a))

def ordinal (hb : 0 < b.batches) (d a : ℕ) (hj : j ≤ ell p d) :=
  splitRow (moveAt hj) (passAt (b:=b) hb d a)

omit [Fact p.Prime] in
theorem pass_index (hb : 0 < b.batches) :
    Indexes (univ : Finset (Pass b (Fin a) d)) (passAt (b:=b) hb d a) :=
  split_index (expand_digit_inj _ _) (split_index (expand_digit_inj _ _) (expand_digit_inj _ _))

omit [Fact p.Prime] in
theorem all_index (hb : 0 < b.batches) (hj : j ≤ ell p d) :
    Indexes (Probe.moves hj ×ˢ (univ : Finset (Pass b (Fin a) d))) (ordinal (b:=b) hb d a hj) :=
  (move_index hj).product (fun hi hj e =>
    (pass_index (b:=b) hb).inj (by rw [card_univ];exact hi) (by rw [card_univ];exact hj) e)

end

variable {j z : X → ℕ}

omit [Fact p.Prime] in
theorem vec_card {A : Type} [Fintype A] (w : Width C n) :
    NatFast C (fun x => Fintype.card (Fin (n x) → A)) := by
  apply (w.capacity (Fintype.card A)).change
  intro x
  rw [Fintype.card_fun,Fintype.card_fin]

omit [Fact p.Prime] in
theorem pass_card (b : Fixed p k) (wd : Width C d) (wa : Width C a) :
    NatFast C (fun x => Fintype.card (Pass b (Fin (a x)) (d x))) := by
  apply ((vec_card (A:=ZMod 2) wd).mul ((vec_card (A:=Fin b.batches) wa).mul
    (vec_card (A:=Tag k) wa))).change
  intro x
  rw [Fintype.card_prod,Fintype.card_prod]

omit [Fact p.Prime] in
theorem slots_fast (hb : 0 < b.batches) (wd : Width C d) (wa : Width C a)
    (hj : ∀ x, j x ≤ ell p (d x)) (read : NatFast C j) (hz : NatFast C z) :
    let y := fun x => ordinal (b:=b) hb (d x) (a x) (hj x) (z x)
    Series C (N:=fun x => ell p (d x)) (fun x => (y x).1) ∧
    Series C (N:=d) (fun x => (y x).2.1) ∧
    Series C (N:=a) (fun x => (y x).2.2.1) ∧
    Series C (N:=a) (fun x => (y x).2.2.2) := by
  have : Nonempty (Fin b.batches) := ⟨⟨0,hb⟩⟩
  have ca := pass_card b wd wa
  have tag := vec_card (A:=Tag k) wa
  have both : NatFast C (fun x => Fintype.card
      ((Fin (a x) → Fin b.batches) × (Fin (a x) → Tag k))) :=
    ((vec_card (A:=Fin b.batches) wa).mul tag).change fun _ => by rw [Fintype.card_prod]
  have passId := hz.mod ca (fun _ => Fintype.card_pos)
  have pairId := passId.mod both (fun _ => Fintype.card_pos)
  exact ⟨move_series (wd.right (Nat.log 2 p)) hj read (hz.div ca),
    digit_series Fintype.card_pos wd (passId.div both),digit_series Fintype.card_pos wa (pairId.div tag),
    digit_series Fintype.card_pos wa (pairId.mod tag (fun _ => Fintype.card_pos))⟩

end Word3.Probe.Link
