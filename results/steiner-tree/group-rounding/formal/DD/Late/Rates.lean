import DD.Late.Profile
import DD.Budget.Commute
import DD.Budget.PairCash

namespace DD.Late
open KSum Finset Price Budget Clock
noncomputable section

/-- Late prices with one power of p included in the functional. -/
def pv (n : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ := Functional late (fun t => p t * q t^n)

theorem pv_eq (f) (n) : pv n f = late (fun t => p t*q t^n*f t) := rfl

theorem ptime {t : ℝ} (h : dusk t) : 0 ≤ t := (cut_pos.trans h).le

theorem qpow (n : ℕ) {t : ℝ} (ht : dusk t) : 0 ≤ q t^n ∧ q t^n ≤ 1 :=
  ⟨pow_nonneg (q_pos (ptime ht)) _,pow_le_one₀ (q_pos (ptime ht)) (q_hi t)⟩

theorem pv_mono {f g : ℝ → ℝ} {c : ℝ} (n : ℕ)
    (h : ∀ t, dusk t → f t ≤ g t) (b : ∀ t, dusk t → g t-f t ≤ c) : pv n f ≤ pv n g := by
  rw [pv_eq,pv_eq]
  apply late_le (c:=c)
  intro t ht
  have p0 := (p_pos t).le
  have qp := qpow n ht
  refine ⟨mul_le_mul_of_nonneg_left (h t ht) (mul_nonneg p0 qp.1),?_⟩
  rw [←mul_sub,mul_comm c,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (sub_nonneg.mpr (h t ht)) qp.2).trans (b t ht)) p0

theorem pv_congr {f g : ℝ → ℝ} (n : ℕ) (h : ∀ t, dusk t → f t = g t) :
    pv n f = pv n g := by
  rw [pv_eq,pv_eq];apply late_ext;intro t ht;rw [h t ht]

theorem pv_positive {f : ℝ → ℝ} {c : ℝ} (n : ℕ)
    (h : ∀ t, dusk t → 0 ≤ f t ∧ f t ≤ c) : 0 ≤ pv n f := by
  rw [←map_zero (pv n)]
  exact pv_mono (c:=c) n (fun t e => (h t e).1)
    (fun t e => by simpa only [Pi.zero_apply,sub_zero] using (h t e).2)

theorem pv_shift (n : ℕ) (f : ℝ → ℝ) :
    pv n (fun t => q t*f t) = pv (n+1) f := by
  rw [pv_eq,pv_eq];congr 1;funext t;rw [pow_succ];ring

theorem pv0 (f : ℝ → ℝ) : pv 0 f = late (fun t => p t*f t) := by
  simp [pv_eq]

theorem pv_p (n : ℕ) : pv n p = tailValue 1 n := by
  refine Eq.trans ?_ (sums 1 n).2
  rw [pv_eq];congr 1;funext t;rw [density];ring

theorem pv_p0 : pv 0 p = δ := (pv_p _).trans (sums ..).2.symm |>.trans nt0
theorem pv_p1 : pv 1 p = e := (pv_p _).trans (sums ..).2.symm |>.trans nt1
theorem pv_p2 : pv 2 p = e₃ := (pv_p _).trans (sums ..).2.symm |>.trans nt2
theorem pv_p3 : pv 3 p = e₄ := (pv_p _).trans (sums ..).2.symm |>.trans nt3
theorem pv_full : pv 0 (fun _ => 1) = s := by simp [pv0,late_plain]

variable {V ι : Type} [DecidableEq V]

def outlook (A : World V ι) (n k : ℕ) (B : Finset V) := pv n (capped A k B)
def more (A : World V ι) (n k : ℕ) (B : Finset V) :=
   outlook A n k B - if B.Nonempty then pv n p else 0
def toll (A : World V ι) (n k : ℕ) (i : V) (B : Finset V) := pv n (covariance A k i B)

theorem visits_zero (A : World V ι) (n k : ℕ) : outlook A n k ∅ = 0 := by
  rw [outlook,←map_zero (pv n)]
  exact pv_congr _ fun _ ht => no_cap _ _ (ptime ht)

theorem more_zero (A : World V ι) (n k : ℕ) : more A n k ∅ = 0 := by simp [more,visits_zero]

theorem toll_zero (A : World V ι) (n k : ℕ) (i : V) : toll A n k i ∅ = 0 := by
  rw [toll,←map_zero (pv n)]
  apply pv_congr
  intro t ht
  rw [covariance,no_cap _ _ (ptime ht)]
  have z : (fun S => missed i S * eligible A k ∅ t S) = 0 := by
    funext S;simp [eligible,live,clear]
  rw [z,map_zero,mul_zero,sub_zero];rfl

variable {A : World V ι} {B C : Finset V} {i : V}
theorem cov_cap (B : Finset V) {t : ℝ} (ht : 0 ≤ t) (hi : i ∈ A.U) (k) :
    0 ≤ covariance A k i B t ∧ covariance A k i B t ≤ p t := by
  have e := cov_bounds k B hi ht
  exact ⟨e.1,e.2.trans (mul_le_of_le_one_right (p_pos _).le
    (sub_le_self _ (cap_profile _ _ _ ht).1))⟩

theorem toll_pos (hi : i ∈ A.U) (n k : ℕ) (B : Finset V) : 0 ≤ toll A n k i B :=
  pv_positive (c:=1) n fun _ ht =>
    have s := cov_cap B (ptime ht) hi k
    ⟨s.1,s.2.trans (p_le (ptime ht))⟩

theorem capped_unit (A : World V ι) (B : Finset V) (k) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ capped A k B t ∧ capped A k B t ≤ 1 :=
  ⟨(cap_profile _ _ _ ht).1,(cap_profile _ _ _ ht).2.trans (cap_bounds _ ht).2⟩

theorem more_nn {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (sub : B ⊆ A.U) : 0 ≤ more A n k B := by
  rcases B.eq_empty_or_nonempty with rfl|ne
  · exact (more_zero ..).ge
  rw [more,ite_eq_left ne,sub_nonneg]
  exact pv_mono (c:=1) _ (fun _ ht => le_min (cap_low hk (ptime ht))
    (nonempty_hit (ptime ht) sub ne))
      fun _ ht => (sub_le_self _ (p_pos _).le).trans (capped_unit _ _ _ (ptime ht)).2

theorem outlook_mono {n k j : ℕ} (A : World V ι) (x : k ≤ j) (sub : B ⊆ C) :
    outlook A n k B ≤ outlook A n j C := by
  exact pv_mono (c:=1) _ (fun _ ht => min_le_min (cap_mono x (ptime ht))
    (visit_le A (ptime ht) sub))
      fun _ ht => (sub_le_self _ (capped_unit A B k (ptime ht)).1).trans
        (capped_unit A C j (ptime ht)).2

theorem more_mono {n k j : ℕ} (hj : 1 ≤ j) (x : k ≤ j) (sub : B ⊆ C) (c : C ⊆ A.U) :
    more A n k B ≤ more A n j C := by
  rcases B.eq_empty_or_nonempty with rfl|ne
  · rw [more_zero];exact more_nn hj n c
  rw [more,more,ite_eq_left ne,ite_eq_left (ne.mono sub)]
  exact sub_le_sub_right (outlook_mono _ x sub) _

end
end DD.Late
