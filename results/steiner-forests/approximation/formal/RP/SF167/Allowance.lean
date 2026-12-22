import RP.SF167.OptionalCost
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}


theorem vertex_bound (t : Era V E) (J : Finset V) :
    (∑ U ∈ g.active t.old,B.lossAt R J ⟨t,U⟩ * t.len) ≤
      100 * (if a.cap J < count g P F t J then (a.cap J:ℚ)*t.len else 0) := by
  let E₀ := fun U : Finset V => a.cap J < count g P F t J ∧
    ∃ x ∈ g.important (R.names J),x ∈ U
  let H := (g.active t.old).filter E₀
  have hs : H ⊆ (g.important (R.names J)).image (g.block t.old) := by
    intro U hu
    obtain ⟨hu,_,x,hx,hU⟩ := mem_filter.mp hu
    exact mem_image.mpr ⟨x,hx,((g.eq_of_in_part (parent_part hu) x).mp hU).symm⟩
  have hv : H.card ≤ 2 * (25*a.cap J) :=
    (card_le_card hs).trans (card_image_le.trans ((g.important_bound _).trans
      (Nat.mul_le_mul_left 2 (R.size J))))
  have hx : (H.card:ℚ) ≤ 2*(25*(a.cap J:ℚ)) := by exact_mod_cast hv
  change (∑ U ∈ g.active t.old,(if E₀ U then (2:ℚ) else 0)*t.len) ≤ _
  rw [←sum_mul,←sum_filter,sum_const,nsmul_eq_mul]
  split
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by norm_num)) t.pos.le
      |>.trans_eq (by ring)
  next hn =>
    have he : H=∅ := eq_empty_of_forall_notMem (fun _ h => hn (mem_filter.mp h).2.1)
    simp [show (g.active t.old).filter E₀=∅ from he]

theorem total_expenses :
    (∑ J,B.expenses R J) ≤ 100*tiny*g.bill F := by
  have h₀ (J) (t) (_ : t ∈ T) := B.vertex_bound R t J
  have he (J) (_hJ : J ∈ (univ : Finset (Finset V))) :
      B.expenses R J ≤ 100*charge g P F T J (a.cap J) := by
    rw [expenses,total.over]
    apply le_trans (sum_le_sum (h₀ J))
    rw [charge,mul_sum]
  have hh := sum_le_sum he
  rw [←mul_sum] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left a.small (by norm_num : (0:ℚ) ≤ 100)).trans_eq
    (mul_assoc ..).symm)

def exclusive (g : Net V E D) (P F : Finset E) (h : History E) (J : Finset V) :=
  (g.labels P h).filter fun i => owners g P F i={J}

omit [Fintype E] [DecidableEq D] tune in
theorem pure_cap (g : Net V E D) (P F : Finset E) (h : History E) :
    (∑ J,(exclusive g P F h J).card) ≤ (g.labels P h).card := by
  have hx : Set.PairwiseDisjoint (↑(univ : Finset (Finset V))) (exclusive g P F h) := by
    intro U _ W _ hne
    exact disjoint_left.mpr fun _ h₁ h₂ => hne (singleton_inj.mp
      ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2))
  rw [←card_biUnion hx]
  exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset ..)

def capital (J : Finset V) :=
    g.bill (tree g P F J)+2*ε/p*g.bill (tree g P F J)+B.expenses R J+
      (exclusive g P F h J).card*B.tol/p

theorem capital_rule (J : Finset V) : p*B.capital R J =
      (p+2*ε)*g.bill (tree g P F J)+p*B.expenses R J+(exclusive g P F h J).card*B.tol := by
  have hp := p_pos.ne'
  unfold capital
  field_simp

theorem capital_max (ht : tiny ≤ ε) :
    (∑ J,B.capital R J) ≤ g.bill F + 110*ε*g.bill F := by
  apply le_of_mul_le_mul_left _ p_pos
  rw [mul_sum]
  simp only [B.capital_rule R,sum_add_distrib,←mul_sum,←sum_mul,exact_trees]
  have hn : (∑ J,((exclusive g P F h J).card:ℚ)) ≤ (g.labels P h).card := by
    exact_mod_cast pure_cap g P F h
  have he := (mul_le_mul_of_nonneg_right hn B.fee).trans_eq B.cost
  have hv := he.trans (mul_le_mul_of_nonneg_left a.vol_le eps_pos.le)
  have ha := B.total_expenses R
  have hb := (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℚ)≤100))
  have hc := ha.trans (mul_le_mul_of_nonneg_right hb (g.bill_nn _))
  have hx := mul_le_mul_of_nonneg_right caps.2.2.1.le (mul_nonneg eps_pos.le (g.bill_nn F))
  linarith only [hv,mul_le_mul_of_nonneg_left hc p_pos.le,hx,mul_nonneg eps_pos.le (g.bill_nn F)]

end Brief
end
end R67.Era.Season.Scene
