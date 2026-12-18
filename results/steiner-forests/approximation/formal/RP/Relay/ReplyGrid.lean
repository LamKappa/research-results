import RP.Relay.End
import RP.Relay.Properties

namespace Relay
open Finset

def trim (s : ℚ) := max 0 (((s/ε).floor:ℚ)*ε)

theorem trim_spec {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ trim x ∧ trim x ≤ x ∧ x ≤ trim x + ε := by
  have ht := Rat.floor_le (x/ε)
  have hu := Rat.lt_floor_add_one (x/ε)
  rw [le_div_iff₀ eps_pos] at ht
  rw [div_lt_iff₀ eps_pos,Int.cast_add,Int.cast_one] at hu
  refine ⟨le_max_left ..,max_le hx ht,?_⟩
  have h : ((x/ε).floor:ℚ)*ε ≤ trim x := le_max_right ..
  linarith only [hu,h]

namespace Desk
variable {I : Type} [DecidableEq I] (m : Desk I) {s w v : I → ℚ} {B : ℚ}

def ideal (s : I → ℚ) (i : I) := if m.far i then J else s i

def setRate (v : I → ℚ) (i : I) := if m.far i then ε else trim (v i)

def Admitted (s v w : I → ℚ) (B : ℚ) : Prop :=
  (∑ i ∈ m.keys, (m.ideal s i*m.y i-J*w i)*v i) ≤
    B+∑ i ∈ m.keys, m.fee s i

omit [DecidableEq I] in
theorem ideal_ok (hs : pricesOK m s) : pricesOK m (m.ideal s) := by
  intro i hi
  unfold ideal
  split
  · exact ⟨Jpos.le,le_rfl⟩
  · exact hs i hi

omit [DecidableEq I] in
theorem diff (hs : pricesOK m s) (hw : m.tight w) (hv : m.Weights v)
    (hz : ∀ i ∈ m.keys, m.far i = true → v i=0)
    {i : I} (hi : i ∈ m.keys) :
    (s i*m.y i-J*w i)*m.setRate v i ≤ (m.ideal s i*m.y i-J*w i)*v i+ε*m.y i := by
  have hy := (m.positive i hi).le
  have h₁ : J*w i ≤ m.y i :=
    (mul_le_of_le_one_left (hw _ hi).1 Jone).trans (hw _ hi).2
  have h₂ : 0 ≤ J*w i := mul_nonneg Jpos.le (hw _ hi).1
  have h₃ := mul_le_of_le_one_left hy ((hs _ hi).2.trans Jone)
  have h₄ := mul_nonneg (hs _ hi).1 hy
  by_cases hf : m.far i
  · rw [setRate,ite_eq_left hf,hz i hi hf,mul_zero]
    linarith only [mul_le_mul_of_nonneg_right (show s i*m.y i-J*w i ≤ m.y i by
      linarith only [h₂,h₃]) eps_pos.le]
  · rw [setRate,ite_eq_right hf,ideal,ite_eq_right hf]
    have ht := trim_spec (hv _ hi).1
    have hm := mul_nonneg (show 0 ≤ s i*m.y i-J*w i+m.y i by linarith only [h₁,h₄])
      (sub_nonneg.mpr ht.2.1)
    linarith only [hm,mul_le_mul_of_nonneg_left ht.2.2 hy]

omit [DecidableEq I] in
theorem round_reply (hs : pricesOK m s) (hw : m.tight w) (hv : m.Weights v)
    (hz : ∀ i ∈ m.keys, m.far i = true → v i=0)
    (h : m.Admitted s v w B) :
    m.ReplyBound s (m.setRate v) w B ∧
    (∀ i ∈ m.keys, m.far i = true → m.setRate v i = ε) := by
  refine ⟨⟨?_,?_⟩,fun i _ h => ite_eq_left h⟩
  · intro i hi
    unfold setRate
    split
    · exact ⟨eps_pos.le,eps_small⟩
    · have h := trim_spec (hv _ hi).1
      exact ⟨h.1,h.2.1.trans (hv _ hi).2⟩
  · have h' := sum_le_sum (s:=m.keys) fun _ hi => m.diff hs hw hv hz hi
    rw [sum_add_distrib,←mul_sum] at h'
    unfold Admitted at h
    unfold Y
    linarith only [h,h']

end Desk
end Relay

