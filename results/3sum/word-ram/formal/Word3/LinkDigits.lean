import Word3.SeriesBlock
import Word3.ProbeAxes
import Word3.RankPacking

/-! The projection array's first coordinate is most significant. The
directory codec takes it as least significant, so both directions of
this change are explicitly implemented. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}

variable {A B : Type} {v : (x : X) → Fin (n x) → A}

theorem every (h : Series C v) (w : Width C n) (pred : A → Prop) [DecidablePred pred] :
    Tests C (fun x => ∀ i, pred (v x i)) := by
  let cost := fun x i => boolNat (¬pred (v x i))
  have total := NatFast.sum (f:=cost) w.read w.short.tiny
    (fun e i hi => h.get e i hi (fun a => boolNat (¬pred a)))
  apply Tests.change (P:=fun x => (∑ i, cost x i) = 0) (total.eq (NatFast.const C _))
  intro x
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [cost,boolNat]

theorem vec_code (h : Series C v) (w : Width C n) (c : Codec A) (hc : 0 < c.radix) :
    NatFast C (fun x => (Codec.vec (n x) c).value (v x)) :=
  NatFast.pack hc w.read w.short.tiny (w.short.pow c.radix) (fun x i => c.code (v x i))
    (fun e i hi => h.get e i hi c.value)

theorem pair_value (c : Codec A) (r : Codec B) (z : A × B) :
    (c.pair r).value z = r.value z.2 + r.radix * c.value z.1 := rfl

theorem bit_code {P : X → Prop} [DecidablePred P] (h : Tests C P) :
    NatFast C (fun x => Codec.bit.value (decide (P x))) := by
  apply NatFast.change h
  intro x
  by_cases hh : P x
  · rw [decide_eq_true hh,boolNat,ite_eq_left hh];rfl
  · rw [decide_eq_false hh,boolNat,ite_eq_right hh];rfl

theorem bit_symbol {P : X → Prop} [DecidablePred P] (h : Tests C P) :
    Ram.Static C (fun x => decide (P x)) :=
  Ram.Static.decode _ Codec.bit.value_inj (bit_code h)

variable [Fact p.Prime] {z : (x : X) → Direct p (n x)}

theorem projection (w : Width C n)
    (h : NatFast C (fun x => Rank.Packed.pack (z x))) : Series C z := by
  constructor
  intro Y E π e j hj
  apply Ram.Static.decode ZMod.val (ZMod.val_injective _)
  let i := fun y => n (π y)-1-(j y).val
  have h0 : NatFast E i :=
    ((e.nat w.read).sub (NatFast.const E 1)).sub hj
  have hw : LogCount E.n i := (e.length w.short).of_le fun _ => by unfold i;omega
  apply ((e.nat h).fixedDigit h0 hw p (NeZero.pos _)).change
  intro y
  have h' := Rank.Packed.digit_at (p:=p) (Rank.Packed.pack (z (π y))) (j y)
  rw [Rank.Packed.unpack_pack,Rank.Packed.digit,ite_eq_left (j y).isLt] at h'
  exact h'.symm

omit [Fact p.Prime] in
theorem projection_word (w : Width C n)
    (h : Series C z) : NatFast C (fun x => Rank.Packed.pack (z x)) := by
  unfold Rank.Packed.pack
  apply NatFast.sum w.read w.short.tiny
  intro Y E π e j hj
  have hi := ((e.nat w.read).sub (NatFast.const E 1)).sub hj
  exact (h.get e j hj ZMod.val).mul (hi.fixedPower
    ((e.length w.short).of_le fun _ => by omega) p)

theorem word_direct (w : Width C n) (h : Series C z) :
    NatFast C (fun x => (Axes.directCode p (n x)).value (z x)) :=
  vec_code h w (Codec.digit p) (NeZero.pos p)

end Word3.Probe.Link
