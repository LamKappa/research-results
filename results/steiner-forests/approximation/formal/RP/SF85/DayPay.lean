import RP.SF85.ActiveAge
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era.Season
variable [tune : Precision]
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


def due (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :=
  2*k/((participants g P F r J).card:ℚ)

def seat (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :=
  due g P F r J/(count g P F r J:ℚ)

def assisted (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (r : Era V E) (J : Finset V) :=
  soloNow g P F r J ∨ prior g P F T r J

def pad := ε*(baseRank:ℚ)

theorem pad_nn : 0≤pad := mul_nonneg eps_pos.le positive_base.le

def allowance (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (r : Era V E) (J : Finset V) :=
  if validZone g P F T s l r (chamber g r J) then 0
    else due g P F r J + if assisted g P F T r J then pad else 0

omit tune in
theorem due_nn (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :
    0 ≤ due g P F r J := div_nonneg (mul_nonneg (by norm_num) k_pos.le) (Nat.cast_nonneg _)

omit tune in
theorem seat_nn (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :
    0 ≤ seat g P F r J := div_nonneg (due_nn ..) (Nat.cast_nonneg _)

theorem allowance_nn (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (r : Era V E) (J : Finset V) :
    0 ≤ allowance g P F T s l r J := by
  unfold allowance
  split
  · exact le_rfl
  · exact add_nonneg (due_nn ..) (by split;exact pad_nn;exact le_rfl)

omit tune in
theorem due_share (hj : J ∈ working g P F r) :
    (∑ _ ∈ traffic g P F r J, seat g P F r J) = due g P F r J := by
  have h₀ : (0:ℚ) < count g P F r J := by exact_mod_cast working_iff.mp hj
  rw [sum_const,nsmul_eq_mul,seat]
  exact mul_div_cancel₀ _ h₀.ne'

omit tune in
theorem due_solo (hs : soloNow g P F r J) : due g P F r J=2*k := by
  unfold soloNow at hs
  rw [due,hs,Nat.cast_one,div_one]

omit tune in
theorem due_many (hj : J ∈ working g P F r) (hne : ¬soloNow g P F r J) :
    due g P F r J ≤ k := by
  have h1 : 0 < (participants g P F r J).card :=
    card_pos.mpr ⟨J,attends_self (working_iff.mp hj)⟩
  have h2 : (2:ℚ) ≤ (participants g P F r J).card := by
    exact_mod_cast (show 2 ≤ (participants g P F r J).card by unfold soloNow at hne;omega)
  exact (div_le_iff₀ (by linarith only [h2])).mpr
    (by linarith only [mul_le_mul_of_nonneg_left h2 k_pos.le])

omit tune in
theorem due_all (hj : J ∈ working g P F r) : due g P F r J ≤ 2*k := by
  by_cases hh : soloNow g P F r J
  · exact (due_solo hh).le
  · exact (due_many hj hh).trans (by linarith only [k_pos])

theorem can_claim (hn : ¬validZone g P F T s l r (chamber g r J)) :
    due g P F r J ≤ allowance g P F T s l r J := by
  rw [allowance,ite_eq_right hn]
  exact le_add_of_nonneg_right (by split;exact pad_nn;exact le_rfl)

theorem can_cover (hn : ¬validZone g P F T s l r (chamber g r J))
    (ha : assisted g P F T r J) :
    allowance g P F T s l r J=due g P F r J+pad := by
  rw [allowance,ite_eq_right hn,ite_eq_left ha]

include hc
omit tune in
theorem unique_assisted (hr : r ∈ T) (C : Finset V) :
    ((attending g P F r C).filter (assisted g P F T r)).card ≤ 1 := by
  apply card_le_one.mpr
  intro J hj K hk
  obtain ⟨hj',ha⟩ := mem_filter.mp hj
  obtain ⟨hk',hb⟩ := mem_filter.mp hk
  rcases ha with h|h
  · unfold soloNow at h
    rw [attending_defined hj'] at h
    exact card_le_one.mp h.le _ hj' _ hk'
  rcases hb with h'|h'
  · unfold soloNow at h'
    rw [attending_defined hk'] at h'
    exact card_le_one.mp h'.le _ hj' _ hk'
  exact unique_prior hc hr hj' hk' h h'

omit tune in
theorem full_charge (hr : r ∈ T) (hC : C ∈ clusters g r) :
    ∑ J ∈ attending g P F r C,due g P F r J=2*k := by
  let A := attending g P F r C
  have h₀ : 0 < (A.card:ℚ) := by exact_mod_cast card_pos.mpr (class_active hc hr hC)
  have eq (J : Finset V) (hj : J ∈ A) : due g P F r J=2*k/A.card := by
    rw [due,attending_defined hj]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ h₀.ne'

theorem exception_bound (hr : r ∈ T) (hC : C ∈ clusters g r) (s : ℚ) (l : Shift) :
    (∑ J ∈ attending g P F r C, allowance g P F T s l r J) ≤
     (1+pad)*gap g P F T s l r C := by
  let A := attending g P F r C
  have eq (J : Finset V) (hj : J ∈ A) :
      allowance g P F T s l r J =
      if validZone g P F T s l r C then 0 else
        due g P F r J + (if assisted g P F T r J then pad else 0) := by
    rw [allowance,(attending_iff.mp hj).2]
  rw [sum_congr rfl eq,gap]
  split
  · simp
  · rw [mul_one,sum_add_distrib,full_charge hc hr hC,←sum_filter,sum_const,nsmul_eq_mul]
    have hx : (↑(A.filter (assisted g P F T r)).card:ℚ) ≤ 1 := by
      exact_mod_cast unique_assisted hc hr C
    unfold k
    linarith only [mul_le_mul_of_nonneg_right hx pad_nn]
end Era.Season
end
end R85
