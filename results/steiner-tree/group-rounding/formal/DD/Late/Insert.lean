import DD.Late.Rates
/-! Equation (16), with a single auxiliary score per reachable set.
The cap applied by the receiving branch may differ from the one used by
the downstream sender. -/
namespace DD.Late
open Clock Finset Price Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {i : V} {B C : Finset V}

theorem visits_union {k : ℕ} (B : Finset V) (hi : i ∈ A.U) {t : ℝ} (ht : 0 ≤ t) :
    p t+q t*capped A k B t-covariance A k i B t ≤ visits A (insert i B) t := by
  have q0 : A.mean t (missed i) = p t := mean_miss A.rates.toCover hi _
  have z : p t+q t*capped A k B t-covariance A k i B t =
      A.mean t (fun S => missed i S + eligible A k B t S - missed i S*eligible A k B t S) := by
    rw [Lin.sub,Lin.add,q0,eligibility _ _ _ ht,covariance,Price.q];ring
  rw [z]
  apply A.lower ht
  intro S _
  by_cases e : i ∈ S
  · simp [missed,e,live,clear]
  · have l : live (insert i B) S = live B S := by simp [live,clear,e]
    rw [l,missed,ite_eq_right e,zero_mul,zero_add,sub_zero]
    exact (eligible_bounds _ _ _ ht _).2

theorem next_step {n k j : ℕ} (nk : n ≤ k) (nj : n+1 ≤ j)
    (hi : i ∈ A.U) (sub : insert i B ⊆ C) {t} (ht : 0 ≤ t) :
    p t + q t * capped A n B t - covariance A k i B t ≤ capped A j C t := by
  have c := (cov_bounds k B hi ht).1
  have b := (cap_profile A n B ht).2
  apply le_min
  · refine (sub_le_self _ c).trans (le_trans ?_ (cap_mono nj ht))
    rw [cap_inc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b (q_pos ht))
  have z : capped A n B t ≤ capped A k B t := min_le_min (cap_mono nk ht) le_rfl
  exact (sub_le_sub_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left z (q_pos ht))) _).trans
    ((visits_union B hi ht).trans (visit_le _ ht sub))

theorem insertion {n k j : ℕ} (nk : n ≤ k) (nj : n+1 ≤ j)
    (hi : i ∈ A.U) (sub : insert i B ⊆ C) (r : ℕ) :
    outlook A (r+1) n B ≤ more A r j C + toll A r k i B := by
  have ne : C.Nonempty := ⟨i,sub (mem_insert_self ..)⟩
  have q0 : pv r (fun t => p t + q t*capped A n B t - covariance A k i B t) ≤
      pv r (capped A j C) := by
    refine pv_mono (c:=2) r (fun t ht => next_step nk nj hi sub (ptime ht)) ?_
    intro t ht
    have u := ptime ht
    have v := mul_nonneg (q_pos u) (capped_unit A B n u).1
    linarith [(p_pos t).le,(cov_cap B u hi k).2,(capped_unit A C j u).2]
  rw [Lin.sub,Lin.add,pv_shift] at q0
  rw [more,ite_eq_left ne,toll,outlook,outlook]
  linarith only [q0]

theorem more_step {n k j : ℕ} (nk : n ≤ k) (nj : n+1 ≤ j)
    (hi : i ∈ A.U) (sub : insert i B ⊆ C) (ne : B.Nonempty) (r : ℕ) :
    pv (r+1) p + more A (r+1) n B ≤ more A r j C + toll A r k i B := by
  have e := insertion nk nj hi sub r
  rw [more,ite_eq_left ne];linarith

theorem more_bound {k : ℕ} (n : ℕ) (A : World V ι) (B : Finset V)
    (hk : 1 ≤ k) :
    more A n k B ≤ pv n (reachCap k) - pv n p := by
  rcases B.eq_empty_or_nonempty with rfl|ne
  · rw [more_zero,sub_nonneg]
    exact pv_mono (c:=1) _ (fun t h => cap_low hk (ptime h))
      fun t h => (sub_le_self _ (p_pos _).le).trans (cap_bounds k (ptime h)).2
  rw [more,ite_eq_left ne]
  exact sub_le_sub_right (pv_mono (c:=1) n
    (fun t ht => (cap_profile A k B (ptime ht)).2)
    fun t h => (sub_le_self _ (cap_profile A k B (ptime h)).1).trans (cap_bounds k (ptime h)).2) _

theorem shift_cap (n k : ℕ) :
    pv n (reachCap (k+1)) = pv n p + pv (n+1) (reachCap k) := by
  rw [show reachCap (k+1) = _ from funext (cap_inc k),Lin.add,pv_shift]

theorem cap2_charge (A : World V ι) (B : Finset V) : more A 0 2 B ≤ e := by
  apply (more_bound 0 A B (by decide : 1 ≤ 2)).trans
  rw [show (2:ℕ) = 1+1 from rfl,shift_cap,show reachCap 1 = p from funext cap_one,pv_p1]
  linarith

theorem cap3_charge (A : World V ι) (B : Finset V) : more A 0 3 B ≤ e+e₃ := by
  apply (more_bound 0 A B (by decide : 1 ≤ 3)).trans
  rw [show (3:ℕ) = 1+1+1 from rfl,shift_cap,shift_cap,
    show reachCap 1 = p from funext cap_one,pv_p1,pv_p2]
  linarith

theorem cap4_charge (A : World V ι) (B : Finset V) : more A 0 4 B ≤ e+e₃+e₄ := by
  apply (more_bound 0 A B (by decide : 1 ≤ 4)).trans
  rw [show (4:ℕ) = 1+1+1+1 from rfl,shift_cap,shift_cap,shift_cap,
    show reachCap 1 = p from funext cap_one,pv_p1,pv_p2,pv_p3]
  linarith

end
end DD.Late
