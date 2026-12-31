import DD.Late.Tree
import DD.Survival

namespace DD.Late
open KSum Finset Twig Reduce Port
noncomputable section
variable {V : Type} [DecidableEq V] {i j t : BTree V} {w L R a b : ℝ}

theorem bound_gain (R : ℝ) (i j : BTree V) (a b : ℝ) (U : Finset V) :
    gain R i a j b U ≤ route (wet U i) (wet U j) (pair R U i a) (pair R U j b)
      (near i a) (near j b) := by
  rw [gain]
  split
  · exact route_nonneg ..
  · exact min_le_right ..

theorem gain_nn (hi : i.Nonneg) (ha : 0 ≤ a) (hj : j.Nonneg) (hb : 0 ≤ b) (U : Finset V) :
    0 ≤ gain R i a j b U ∧ gain R i a j b U ≤ max (near i a) (near j b) := by
  have both : 0 ≤ max (near i a) (near j b) :=
    (le_min (leg_nn hi ha) (leg_nn hj hb)).trans (min_le_max ..)
  unfold gain
  split
  · exact ⟨le_rfl,both⟩
  · exact ⟨le_min both (route_nonneg ..),min_le_left ..⟩

theorem tip (v : V) (U : Finset V) (hw : 0 ≤ w) (L : ℝ) (R : ℝ) :
    Plan (pair R U (.tip v) w) (wet U (.tip v)) (near (.tip v) w) L
      (cap (.tip v) w L) (price R U (.tip v) w L) := by
  by_cases h : v ∈ U
  · refine ⟨0,le_rfl,le_rfl,?_,?_,?_,fun z => (lt_irrefl _ z).elim⟩
    · simp [pair,table,Port.edge,h,price]
    · simp [wet,h]
    · simp [wet,h]
  · refine ⟨0,le_rfl,le_rfl,?_,?_,?_,fun z => (lt_irrefl _ z).elim⟩
    · simp [pair,table,Port.edge,h,price,hw]
    · simp [pair,table,Port.edge,h,price]
    · simp [pair,table,Port.edge,h,price,near,BTree.near]

/-- One real late forest comparison for a fixed mask. The minimum table
may have used any alternative allowed in the full branch. -/
theorem actual (ht : t.Nonneg) (sz : t.cost ≤ R) (hw : 0 ≤ w) (hl : 0 ≤ L) (U : Finset V) :
    Plan (pair R U t w) (wet U t) (near t w) L (cap t w L) (price R U t w L) := by
  induction t generalizing w L with
  | tip v =>
    exact tip v U hw L R
  | fork v i a j b l r =>
    have lr := lawful (U:=U) ((cost_nonneg ht).trans sz) ht
    have station := fun m => wait_near (U:=U) ht sz m
    obtain ⟨hi,ha,hj,hb⟩ := ht
    have side (m : wet U i ∨ wet U j) := station ((wet_join ..).mpr m)
    have A := leg_nn hi ha
    have B := leg_nn hj hb
    have H := le_min A B
    have size : i.cost+a+j.cost+b ≤ R := sz
    have u := l hi (by linarith [cost_nonneg hj]) ha B
    have s := r hj (by linarith [cost_nonneg hi]) hb A
    rw [wet_join]
    exact Late.fork u s lr hw hl side (pot_nn i j H _ w L) (pot_nn j i H _ w L)
      (pot_le _ _ H _ _ _) (pot_le _ _ H _ _ _) (pot_go i j _ _ w L) (pot_go j i _ _ w L) (bound_gain R i j a b U)

theorem exit_price (ht : t.Nonneg) (sz : t.cost ≤ R) (hw : 0 ≤ w)
    (hl : 0 ≤ L) (v : V) (U : Finset V) :
    due R t w v L U ≤ price R U t w L + L*Clock.unmarked (labels t) U := by
  have h := (actual ht sz hw hl U).exit
  have b : fee U v L ≤ L := by rw [fee];split;exact hl;exact le_rfl
  by_cases z : labels t ⊆ U
  · rw [ite_eq_right (show ¬wet U t by exact not_not.mpr z),ite_eq_right
      (show ¬wet U t by exact not_not.mpr z)] at h
    rw [Clock.unmarked,ite_eq_left z,mul_one,due,out]
    exact (min_le_right ..).trans ((add_le_add le_rfl b).trans h)
  · have u : wet U t := z
    rw [ite_eq_left u,ite_eq_left u] at h
    rw [Clock.unmarked,ite_eq_right z,mul_zero,due,out]
    exact (min_le_min le_rfl (add_le_add le_rfl b)).trans h
end
end DD.Late
