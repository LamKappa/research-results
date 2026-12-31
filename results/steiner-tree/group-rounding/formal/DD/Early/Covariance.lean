import DD.Early.Bands
import DD.Early.Joint
import DD.Early.AllClear

namespace DD.Early
open KSum Finset Clock Price Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}

theorem trigger_pay {t : BTree V} {w : ℝ} (h : A.Region t) (hw : 0 ≤ w) (S) :
    hit t S * slack t w ≤ Y t w S := by
  rw [decomposition h hw]
  exact le_add_of_nonneg_right (mul_nonneg (nohit_nn ..) (reduced_nn ..))

theorem kink_mono {l} (hl : 0 ≤ l) (d k : ℝ) : Monotone (kink d k l) :=
  fun _ _ h => add_le_add
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right h d)) (p_pos l).le)
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right h k)) (q_pos hl))

namespace Site
variable (c : Site V)
def offset := min c.k c.u + min c.k c.v' - c.k
def overlapPay := min c.o (c.u+c.v'-c.k)

def combined (l : ℝ) :=
  kink c.d c.k l (c.u+c.v') - kink c.d c.k l c.u - kink c.d c.k l c.v'

omit [DecidableEq V] in
theorem grouped (l : ℝ) :
    c.combined l = p l*c.o + q l*c.offset := by
  have r : c.k ≤ c.u+c.v' := (min_le_right ..).trans (min_le_left ..)
  have d : c.d ≤ c.u+c.v' := (min_le_left ..).trans r
  rw [combined,c.kink_id,c.kink_id,c.kink_id,min_eq_left r,min_eq_left d,o,offset,
    min_comm c.u c.d,min_comm c.v' c.d];ring

variable {c} (w : c.OK A)
include w
theorem offset_pay : c.overlapPay ≤ c.offset := by
  obtain ⟨n,x,y,d,u⟩ := w.overlap_range
  have k : c.d ≤ c.k := min_le_left ..
  have a : c.overlapPay ≤ c.o := min_le_left ..
  have b : c.overlapPay ≤ c.u+c.v'-c.k := min_le_right ..
  rw [offset];simp only [min_def];split_ifs <;> linarith

theorem adjusted (l) :
    0 ≤ c.overlapPay ∧ c.overlapPay ≤ c.o ∧
    p l*c.o + q l*c.overlapPay ≤ c.combined l ∨ l < 0 := by
  rcases le_or_gt 0 l with r|r
  · have k : c.k ≤ c.u+c.v' := (min_le_right ..).trans (min_le_left ..)
    rw [grouped]
    exact Or.inl ⟨le_min w.overlap_range.1 (sub_nonneg.mpr k),min_le_left ..,
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (offset_pay w) (q_pos r))⟩
  · exact Or.inr r

theorem triggered_bill {l} (h : 0 ≤ l) (S : Finset V) :
    hit c.i S*kink c.d c.k l c.u + hit c.j S*kink c.d c.k l c.v' +
      (hit c.i S*hit c.j S)*c.combined l ≤ kink c.d c.k l (c.sumY S) := by
  have z : 0 ≤ c.d := le_min w.k0 w.z0
  have left : hit c.i S*c.u ≤ Y c.i c.a S := trigger_pay w.part.left w.part.legal.2.1 S
  have right : hit c.j S*c.v' ≤ Y c.j c.b S := trigger_pay w.part.right w.part.legal.2.2.2 S
  apply le_trans _ (kink_mono h _ _ (add_le_add left right))
  rcases hit_values c.i S with e|e <;> rcases hit_values c.j S with a|a <;>
    simp only [combined,e,a,zero_mul,one_mul,zero_add,add_zero,kink_zero z w.k0] <;>
    linarith

def trigCoin (c : Site V) (A : World V ι) (l) := A.co (trigger c.i) (trigger c.j) l

theorem covariance_lower {l} (hl : 0 ≤ l) :
    (q l)^2 * c.trigCoin A l * c.combined l ≤ c.pressure A l := by
  have a := w.part.left.sub (hits _)
  have b := w.part.right.sub (hits _)
  have t := A.lower hl (fun S _ => triggered_bill w hl S)
  rw [Lin.add,Lin.add,Lin.times,Lin.times,Lin.times,hit_law w.part.left,
    hit_law w.part.right] at t
  have e : A.mean l (fun S => hit c.i S*hit c.j S) = p l^2 + c.trigCoin A l := by
    rw [trigCoin,World.co_eq a b,excess]
    change avg A.J A.G A.x l A.U (fun S => missed (trigger c.i) S*missed (trigger c.j) S) = _
    rw [joint_miss a b,p];ring
  rw [e] at t
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sub_le_sub_right t (c.anchor l)) (sq_nonneg (q l)))
  rw [anchor,combined,q];exact le_of_eq (by ring)

def bns (c : Site V) (A : World V ι) (j) := A.paidPair (trigger c.i) (trigger c.j) j

theorem mixed_cost :
    c.bns A 1*(c.o-c.overlapPay) + c.bns A 0*c.overlapPay ≤ Budget.early (c.pressure A) := by
  unfold bns World.paidPair bonus
  rw [← Lin.times,←Lin.times,←Lin.add]
  refine Budget.compare (by fun_prop) (pressure_cont ..) ?_
  intro l hl
  have z : 0 ≤ c.trigCoin A l := by
    have x := w.part.left.sub (hits _)
    have y := w.part.right.sub (hits _)
    rw [trigCoin,World.co_eq x y];exact excess_nn A.rates.toCover hl.1.le x y
  have y := ((adjusted w l).resolve_right hl.1.not_gt).2.2
  apply le_trans _ (covariance_lower w hl.1.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left y (mul_nonneg (sq_nonneg _) z))
  unfold trigCoin World.co q
  rw [pow_zero,pow_one];exact le_of_eq (by ring)
end Site
end
end DD.Early
