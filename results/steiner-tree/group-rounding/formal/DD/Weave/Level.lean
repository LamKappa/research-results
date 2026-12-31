import DD.Weave.Signed
namespace DD.Weave
open Price KSum Twig Budget Finset Early Tile Tile.Kind
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι} {t u : BTree V} {p : ℝ}

def discount (A : World V ι) (p : ℝ) (t : BTree V) :=
  if tag A p t = Z then massLow (A.rate t) else 0

theorem bracket (m : A.Region t) (p : ℝ) :
    0 ≤ discount A p t ∧ discount A p t ≤ δ₃ := by
  have h : (0:ℝ) ≤ δ₃ := by norm_num [δ₃,s]
  rw [discount];split
  · exact ⟨le_min m.low_mass h,min_le_right ..⟩
  · exact ⟨le_rfl,h⟩

theorem compare_low (m : A.Region t) (l : labels t ⊆ labels u) (d : tag A p t = Z) :
    discount A p u ≤ discount A p t := by
  rw [discount,discount,ite_eq_left d]
  split
  · exact low_mono m.positive (A.rate_mono l)
  · exact le_min m.low_mass (by norm_num [δ₃,s])

theorem lit (k : Kind) (i : k ≠ T) :
    (k.level:ℝ) = if k = Z then 0 else δ := by
  cases k <;> first | exact False.elim (i rfl) | norm_num [Kind.level,cd,cs,δ,s]

theorem loan_cast (m : A.Region t) (p0 : InBand p) (i : Inner t) :
    retainedRate A p t = ((tag A p t).level:ℝ) + discount A p t := by
  rw [true_light m i p0,discount,lit _ (tag_inner _ _ i)]
  split <;> simp

theorem top_rate (m : A.Region t) (p0 : InBand p) (i : Inner t) :
    ((tag A p t).level:ℝ) + discount A p t ≤ mass A t p :=
  (loan_cast m p0 i).symm.trans_le (from_below ..)

theorem cap_cast (k : Kind) (i : k ≠ T) :
    (k.upper:ℝ) = if k = Z then δ₃ else Imax := by
  cases k <;> first | exact False.elim (i rfl) | norm_num [Kind.upper,Imax,cd3,cs,δ₃,s]

theorem cover_near (m : A.Region t) (p0 : InBand p) (i : Inner t) :
    mass A t p ≤ ((tag A p t).upper:ℝ) -
      (if tag A p t = Z then δ₃ - discount A p t else 0) := by
  apply (left_bound m p0).trans
  rw [oneSide,ite_eq_right (tag_inner _ _ i),cap_cast _ (tag_inner _ _ i),discount]
  split_ifs <;> exact le_of_eq (by ring)

theorem tip_up : (T.upper:ℝ) = s := change_units.1

theorem phase_value (m : Inner t) (e : ¬Late.cherry t) (a b : ℝ) :
    phase A t p a b = if tag A p t == Z then b else a := by
  rw [major_tag A p m e,phase];split <;> simp

theorem one_angle (m : Inner t) (e : ¬Late.cherry t) (k : tag A p t = N) :
    p ≤ A.slice t := by
  by_contra d
  rw [major_tag A p m e,ite_eq_right d] at k
  contradiction

theorem lower_chip (A : World V ι) (p : ℝ) (t : BTree V) (d : ℝ) (w : ℝ) :
    (if tag A p t == Z then massLow (A.rate t)*(slack t w/2+3*d/4) else 0) =
    discount A p t*(slack t w/2+3*d/4) := by
  simp only [beq_iff_eq,discount];split <;> simp
end
end DD.Weave
