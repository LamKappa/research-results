import DD.Budget.Super
import DD.Budget.Powers
import DD.Correlation
import DD.Triad
import DD.Layers
/-! At a given height a shortened path may end at any of the reachable
contacts. The profile is capped by a deterministic fraction of this event.
Only expectation over the original finite clock law is used. -/
namespace DD.Late
open KSum Finset Clock Price Budget
noncomputable section

def reachCap (j : ℕ) (t : ℝ) := 1-q t^j
theorem cap_inc (j : ℕ) (t : ℝ) : reachCap (j+1) t = p t + q t * reachCap j t := by
  rw [reachCap,reachCap,pow_succ,q];ring
theorem cap_one (t : ℝ) : reachCap 1 t = p t := by simp [reachCap,q]
theorem q_hi (t : ℝ) : q t ≤ 1 := sub_le_self _ (p_pos _).le
theorem cap_bounds (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ reachCap k t ∧ reachCap k t ≤ 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (q_pos ht) (q_hi _)),sub_le_self _ (pow_nonneg (q_pos ht) _)⟩
theorem cap_mono {i j : ℕ} (le : i ≤ j) {t : ℝ} (ht : 0 ≤ t) : reachCap i t ≤ reachCap j t :=
  sub_le_sub_left (pow_le_pow_of_le_one (q_pos ht) (q_hi _) le) _
theorem cap_low {k : ℕ} (ne : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    p t ≤ reachCap k t := (cap_one t).symm.trans_le (cap_mono ne ht)

variable {V ι : Type} [DecidableEq V]

def live (B S : Finset V) := 1 - clear B S
def visits (A : World V ι) (B : Finset V) (t : ℝ) := A.mean t (live B)
def capped (A : World V ι) (k : ℕ) (B : Finset V) (t : ℝ) :=
   min (reachCap k t) (visits A B t)
def portion (A : World V ι) (k : ℕ) (B : Finset V) (t : ℝ) :=
   if visits A B t ≤ reachCap k t then 1 else reachCap k t / visits A B t
def eligible (A : World V ι) (k : ℕ) (B : Finset V) (t : ℝ) (S : Finset V) :=
   portion A k B t * live B S
def covariance (A : World V ι) (k : ℕ) (i : V) (B : Finset V) (t : ℝ) :=
   A.mean t (fun S => missed i S * eligible A k B t S) - p t * capped A k B t

variable {A : World V ι} {i : V} {B C : Finset V} {t : ℝ} {k : ℕ}

theorem live_nn (B S : Finset V) : 0 ≤ live B S ∧ live B S ≤ 1 := by
  unfold live clear;split <;> norm_num

theorem live_mono (B : Finset V) : Monotone (live B) :=
  fun _ _ h => sub_le_sub_left (clear_anti _ h) _

theorem hit_in (i : V) (h : i ∈ B) (S) : missed i S ≤ live B S := by
  by_cases x : i ∈ S
  · have z : ¬Disjoint B S := fun d => disjoint_left.mp d h x
    simp [live,clear,z,missed,x]
  · rw [missed,ite_eq_right x];exact (live_nn ..).1

theorem live_comm (B S : Finset V) : live B S = live S B := by
  simp only [live,clear,disjoint_comm]

theorem visits_bounds (A : World V ι) (B : Finset V) (ht : 0 ≤ t) :
    0 ≤ visits A B t ∧ visits A B t ≤ 1 := by
  refine ⟨A.nn ht fun _ _ => (live_nn ..).1,?_⟩
  rw [←A.const t 1];exact A.lower ht fun _ _ => (live_nn ..).2

theorem cap_profile (A : World V ι) (k : ℕ) (B : Finset V) (ht : 0 ≤ t) :
    0 ≤ capped A k B t ∧ capped A k B t ≤ reachCap k t :=
  ⟨le_min (cap_bounds _ ht).1 (visits_bounds _ _ ht).1,min_le_left ..⟩

theorem permitted (A : World V ι) (k : ℕ) (B : Finset V) (ht : 0 ≤ t) :
    0 ≤ portion A k B t ∧ portion A k B t ≤ 1 := by
  rw [portion];split
  · exact ⟨zero_le_one,le_rfl⟩
  · rename_i h
    have l := lt_of_not_ge h
    have z := (cap_bounds k ht).1
    exact ⟨div_nonneg z (z.trans l.le),(div_le_one (z.trans_lt l)).mpr l.le⟩

theorem eligibility (A : World V ι) (k : ℕ) (B : Finset V) (ht : 0 ≤ t) :
    A.mean t (eligible A k B t) = capped A k B t := by
  unfold eligible
  rw [Lin.mul]
  change portion A k B t * visits A B t = _
  rw [portion,capped];split
  · rename_i e;rw [one_mul,min_eq_right e]
  · rename_i n
    have l := lt_of_not_ge n
    have z := (cap_bounds k ht).1
    rw [min_eq_left l.le,div_mul_cancel₀ _ (z.trans_lt l).ne']

theorem eligible_bounds (A : World V ι) (k : ℕ) (B : Finset V) (ht : 0 ≤ t) (S) :
    0 ≤ eligible A k B t S ∧ eligible A k B t S ≤ live B S :=
  ⟨mul_nonneg (permitted A k B ht).1 (live_nn ..).1,
    mul_le_of_le_one_left (live_nn ..).1 (permitted A k B ht).2⟩

theorem event_monotone (A : World V ι) (k : ℕ) (B : Finset V) (ht : 0 ≤ t) :
    Monotone (eligible A k B t) :=
  fun _ _ sub => mul_le_mul_of_nonneg_left (live_mono _ sub) (permitted A k B ht).1

theorem visit_le (A : World V ι) (ht : 0 ≤ t) (sub : B ⊆ C) :
    visits A B t ≤ visits A C t := by
  apply A.lower ht
  intro S _
  rw [live_comm,live_comm C]
  exact live_mono _ sub

theorem nonempty_hit (ht : 0 ≤ t) (sub : B ⊆ A.U) (ne : B.Nonempty) :
    p t ≤ visits A B t := by
  obtain ⟨j,hj⟩ := ne
  have e : A.mean t (missed j) = p t := mean_miss A.rates.toCover (sub hj) t
  exact e.symm.trans_le (A.lower ht fun S _ => hit_in j hj S)

theorem no_visit (A : World V ι) (t : ℝ) : visits A ∅ t = 0 := by
  have val : live (∅ : Finset V) = fun _ => 0 := by funext S;simp [live,clear]
  rw [visits,val,A.const]
theorem no_cap (A : World V ι) (k : ℕ) (ht : 0 ≤ t) : capped A k ∅ t = 0 := by
  rw [capped,no_visit,min_eq_right (cap_bounds _ ht).1]

theorem cov_bounds (k : ℕ) (B : Finset V) (hi : i ∈ A.U) (ht : 0 ≤ t) :
    0 ≤ covariance A k i B t ∧ covariance A k i B t ≤ p t * (1-capped A k B t) := by
  have e : A.mean t (missed i) = p t := mean_miss A.rates.toCover hi t
  have z := A.positive_joint ht (missed_mono i) (event_monotone A k B ht)
  rw [e,eligibility _ _ _ ht] at z
  rw [covariance]
  refine ⟨sub_nonneg.mpr z,?_⟩
  have sm : A.mean t (fun S => missed i S * eligible A k B t S) ≤ A.mean t (missed i) := by
    apply A.lower ht
    intro S _
    exact mul_le_of_le_one_right (by rw [missed];split <;> norm_num)
      (((eligible_bounds A k B ht S).2).trans (live_nn ..).2)
  linarith

end
end DD.Late
