import DD.LLP.Rows
/-! End-to-end *algebraic* cost of the weak minimizer and exact repair.
The size parameter N is independent of the numerical objective prices. -/
namespace DD.LLP
open Finset Clock
variable {I V K : Type} [DecidableEq V] [DecidableEq I]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def normalized (D : Finset I) (c : I → K) (i : I) := c i / (∑ j ∈ D, c j)

def solver (G : I → Finset V) (L : List V) (M : List I) (single : V → I)
    (c : I → K) (N : ℕ) :=
  let y := minimize M.toFinset (table G L M) (normalized M.toFinset c) N
  repair M.toFinset G L.toFinset single y (1/(N:K))

variable {D : Finset I} {G : I → Finset V} {k : ℕ} {L : List V} {M : List I}
    {c z : I → K} {single : V → I}

omit [DecidableEq V] [DecidableEq I] in
theorem norm_ok (hc : ∀ i ∈ D, 0 ≤ c i) :
    tame D (normalized D c) ∧
    ∀ y, (∑ i ∈ D, c i)*dot D (normalized D c) y = dot D c y := by
  have nn := sum_nonneg hc
  have uu (i) (mi : i ∈ D) : c i ≤ ∑ j ∈ D, c j := single_le_sum hc mi
  constructor
  · intro i mi
    have lo := hc _ mi
    unfold normalized
    have pos := div_nonneg lo nn
    rcases nn.eq_or_lt with e|e
    · rw [←e,div_zero];norm_num
    have up := (div_le_one e).mpr (uu i mi)
    constructor <;> linarith
  · intro y
    rw [dot,dot,mul_sum]
    refine sum_congr rfl fun i mi => ?_
    rw [←mul_assoc,normalized]
    rcases nn.eq_or_lt with e|e
    · have zero := le_antisymm ((uu i mi).trans e.ge) (hc _ mi)
      rw [zero,zero_div,mul_zero]
    · rw [mul_div_cancel₀ _ e.ne']

theorem specified (m : Complete G L M k single) (hc : ∀ i ∈ M.toFinset, 0 ≤ c i)
    (hz : Valid M.toFinset G z L.toFinset k) (N : ℕ) (hn : 5 ≤ N) :
    let y := solver G L M single c N
    Valid M.toFinset G y L.toFinset k ∧
    dot M.toFinset c y ≤ dot M.toFinset c z +
      ((∑ i ∈ M.toFinset, c i) + 6 * ∑ v ∈ L.toFinset, c (single v)) / (N:K) := by
  have nn : 0 < (N:K) := by exact_mod_cast (show 0 < N by omega)
  have p : 0 ≤ 1/(N:K) := by positivity
  have l : 5*(1/(N:K)) ≤ 1 := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ nn,one_mul];exact_mod_cast hn
  obtain ⟨tc,back⟩ := norm_ok hc
  have a := weak_minimum (fun _ hr => tame_rows hr) tc
    (valid_box m hz) (complete_fits m hz) N (by omega)
  let w := minimize M.toFinset (table G L M) (normalized M.toFinset c) N
  have aw : Approx M.toFinset G w L.toFinset k (1/(N:K)) :=
    complete_approx m a.1 a.2.1
  refine ⟨repair_valid m.toModel aw p l,?_⟩
  let C := ∑ i ∈ M.toFinset, c i
  have better : dot M.toFinset c w ≤ dot M.toFinset c z + C*(1/(N:K)) := by
    have le := mul_le_mul_of_nonneg_left a.2.2 (sum_nonneg hc)
    rw [mul_add,back,back] at le
    exact le
  apply le_trans (repair_cost m.toModel aw p l c hc)
  change dot M.toFinset c w + _ ≤ dot M.toFinset c z + (C+_)/(N:K)
  simp only [div_eq_mul_inv] at better ⊢
  linarith only [better]

theorem uniform (m : Complete G L M k single) (hc : ∀ i ∈ M.toFinset, 0 ≤ c i)
    (hz : Valid M.toFinset G z L.toFinset k) (N : ℕ) (hn : 5 ≤ N)
    (v : K) (hv : ∀ i ∈ M.toFinset, c i ≤ v) :
    let y := solver G L M single c N
    Valid M.toFinset G y L.toFinset k ∧
    dot M.toFinset c y ≤ dot M.toFinset c z +
      (M.toFinset.card + 6 * (L.toFinset.card:K))*v/N := by
  obtain ⟨a,b⟩ := specified m hc hz N hn
  refine ⟨a, b.trans (add_le_add le_rfl ?_)⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [add_mul,mul_assoc]
  have l := Finset.sum_le_sum hv
  have r := Finset.sum_le_sum (s:=L.toFinset) (fun i hi => hv _ (m.atom _ hi).1)
  simp only [sum_const,nsmul_eq_mul] at l r
  exact add_le_add l (mul_le_mul_of_nonneg_left r (by norm_num))

end DD.LLP
