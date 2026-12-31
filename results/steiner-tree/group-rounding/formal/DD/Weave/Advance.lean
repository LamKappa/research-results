import DD.Weave.Owns
import DD.Weave.Guide
namespace DD.Weave
open Price KSum Early Tile Tile.Kind Twig Budget
noncomputable section

def range {V ι : Type} [DecidableEq V] (A : World V ι) (c : Site V) (r : Role) (w : ℝ) :=
  if cutKind r then Late.part A c.tree 3 (ordinary c.left w) else Late.bulk A c.tree 3

theorem whole_share {a : Job} (h : fullRoute a) :
    a.j = Z ∧ a.relay ∧ (a.share:ℝ) = 1 ∧ ¬cutKind a.toRole := by
  have z := (Bool.and_eq_true ..).mp h
  have u := beq_iff_eq.mp z.2
  have r : a.relay := by
    by_contra m
    rw [Role.age,ite_eq_right m] at u
    contradiction
  have k : ¬a.half := by
    intro y;rw [Role.age,ite_eq_left r,ite_eq_left y] at u
    contradiction
  have l : ¬cutKind a.toRole := by
    unfold Role.half Role.delay at k
    simp only [Bool.or_eq_true,not_or] at k
    simp only [cutKind,Bool.or_eq_true,not_or]
    exact k.1.2.1
  exact ⟨beq_iff_eq.mp z.1,r,Slot.unit_rate _ k,l⟩

theorem no_double {a : Job} (r : ¬a.relay) : ¬fullRoute a := fun h => r (whole_share h).2.1

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {z : V} {t : BTree V} {w p : ℝ} {a : Job}

namespace Wire
variable (r : Wire A c z t w)
include r

theorem supply (m : a.relay) :
    held A a.toRole c.tree c.w = (a.share:ℝ)*range A c a.toRole w := by
  have hi : ¬a.hi := fun s => (Slot.high s).2.2.2.1 m
  rw [held,ite_eq_right hi,ite_eq_left m,range,r.crop,r.simple]
  by_cases s : a.lo
  · have f : ¬cutKind a.toRole := by
      have neg := (Slot.guard (Slot.lower s).2.2.1).2.2.1
      simp only [Role.delay,Bool.or_eq_true,not_or] at neg
      simp [cutKind,neg]
    rw [ite_eq_left s,ite_eq_right f]
  · rw [ite_eq_right s];rfl

theorem station (x : Role) :
    (e + if Late.cherry t then e₃ else 0) * directFee x c.left w (slack t w) (Late.cherry t) ≤
      range A c x w + debt A c z t w + e*Late.distance t + retained A t w := by
  have v := retained_nonneg r.child w
  rw [range,directFee]
  by_cases y : cutKind x
  · rw [ite_eq_left y,ite_eq_right (show ¬(Late.cherry t && !cutKind x) by simp [y])]
    by_cases ch : Late.cherry t
    · rw [ite_eq_left ch,Late.zero_first ch,mul_zero,add_zero];exact r.cap_cherry ch
    · rw [ite_eq_right ch,add_zero];exact r.cap_single.trans (le_add_of_nonneg_right v)
  rw [ite_eq_right y]
  by_cases ch : Late.cherry t
  · rw [ite_eq_left ch,ite_eq_left (by simp [ch,y]),Late.zero_first ch,mul_zero,add_zero,
      pair_ret ch]
    exact r.paired_payment ch
  · rw [ite_eq_right ch,add_zero,ite_eq_right (by simp [ch])]
    exact r.regular.trans (le_add_of_nonneg_right v)

theorem quota (x : Role) (m : x.relay) :
    (e + if Late.cherry t then e₃ else 0) * x.share *
        directFee x c.left w (slack t w) (Late.cherry t) ≤
      held A x c.tree c.w + debt A c z t w + e*x.share*Late.distance t + retained A t w := by
  have h := mul_le_mul_of_nonneg_left (r.station x) (Slot.cap_rate x).1
  have a1 := mul_le_of_le_one_left r.debt_pos (Slot.cap_rate x).2
  have a2 := mul_le_of_le_one_left (retained_nonneg r.child w) (Slot.cap_rate x).2
  have pay : held A x c.tree c.w = (x.share:ℝ)*range A c x w := r.supply (a:=⟨x,0,false,0,0⟩) m
  rw [pay]
  change _ ≤ (x.share:ℝ)*range A c x w + _ + _ + _
  linarith only [h,a1,a2]

theorem settle (j : a.j = tag A p t) :
    dues a.toRole c.left w (slack t w) c.rho (Late.cherry t) +
      (if fullRoute a then present t w (innerGap c t w) else 0) ≤
      held A a.toRole c.tree c.w + debt A c z t w + ratioFee a.toRole * Late.distance t +
        retained A t w := by
  have v := retained_nonneg r.child w
  rw [dues,ratioFee]
  by_cases h : a.hi
  · have u := (Slot.high h).2.2.2.1
    rw [ite_eq_left h,ite_eq_right u,ite_eq_right (no_double u),add_zero,add_zero,
        held,ite_eq_left h,ite_eq_left h]
    exact r.high_receipt.trans (le_add_of_nonneg_right v)
  rw [ite_eq_right h,ite_eq_right h,zero_add]
  by_cases m : a.relay
  · rw [ite_eq_left m,ite_eq_left m]
    by_cases full : fullRoute a
    · obtain ⟨k,_,one,crop⟩ := whole_share full
      have nc : ¬Late.cherry t := by
        intro ch
        have e := is_cherry ch A p
        rw [←j,k] at e;contradiction
      rw [r.supply m,range,ite_eq_right crop,one,one_mul,mul_one,mul_one,ite_eq_right nc,
        add_zero,directFee,ite_eq_right (by simp [nc]),ite_eq_left full]
      exact r.full_double
    · rw [ite_eq_right full,add_zero]
      exact r.quota _ m
  · rw [ite_eq_right m,ite_eq_right m,ite_eq_right (no_double m),held,
      ite_eq_right h,ite_eq_right m,zero_mul,zero_add,add_zero,zero_add]
    exact add_nonneg r.debt_pos v
end Wire
end
end DD.Weave
