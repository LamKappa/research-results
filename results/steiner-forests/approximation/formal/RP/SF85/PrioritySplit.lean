import RP.SF85.HeadLane
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
omit tune in
theorem β_pos : 0<β := by norm_num [β,Rates.Q,Rates.θ,Rates.ω]

/- A weight for each letter is sufficient. Maximizing a linear function
of these weights chooses one subset even when some coefficients are
negative. This set is not supplied to the graph algorithm. -/
omit tune [DecidableEq D] [Fintype E] in
theorem earn_exact (hc : ActualClock g P F h Y T) (L : Mask D → ℚ)
    (hl : ∀ i ∈ g.labels P h,0 ≤ L i ∧ L i ≤ β)
    (g₀ g₁ : Era V E → Finset V → ℚ) :
    ∃ S ⊆ (g.labels P h).filter (fun i => 0<L i),
    sumOver g T (fun r U => g₀ r U + L (word g U)*g₁ r U) ≤
      sumOver g T (fun r U => g₀ r U + (if word g U ∈ S then β else 0)*g₁ r U) := by
  let A := g.labels P h
  let C (i) := sumOver g T fun r U => if word g U=i then g₁ r U else 0
  have he (f : Mask D → ℚ) :
      sumOver g T (fun r U => f (word g U)*g₁ r U)=∑ i ∈ A,f i*C i := by
    unfold C
    have hh (i : Mask D) :
        f i*sumOver g T (fun r U => if word g U=i then g₁ r U else 0) =
        sumOver g T (fun r U => f i*(if word g U=i then g₁ r U else 0)) :=
      (total_mul _ _ _ _).symm
    simp_rw [hh]
    rw [←total_all g T A (fun i r U => f i*(if word g U=i then g₁ r U else 0))]
    apply sameOver
    intro r hr U hu
    have ha : word g U ∈ A := appears_public hc hr hu
    simp [mul_ite,ha]
  let S := A.filter fun i => 0<L i ∧ 0<C i
  refine ⟨S,?_,?_⟩
  · exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  rw [total_add,total_add,he L,he (fun i => if i ∈ S then β else 0)]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i hi
  obtain ⟨h₁,h₂⟩ := hl i hi
  by_cases hm : i ∈ S
  · rw [ite_eq_left hm]
    exact mul_le_mul_of_nonneg_right h₂ (mem_filter.mp hm).2.2.le
  rw [ite_eq_right hm,zero_mul]
  rcases h₁.eq_or_lt with hx|hx
  · rw [← hx,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos h₁
    (le_of_not_gt (fun ht => hm (mem_filter.mpr ⟨hi,hx,ht⟩)))

namespace Board
variable (v : Board a cfg s₀ τ)
def splitIncome (U : Finset V) (l : ℚ) : ℚ :=
  if he : ∃ J,a.early (word g U) J then
    if g.width F (Net.tag U)=1 then β*p-l*(p-min p (v.money (word g U)))
    else if g.width F (Net.tag U)=2 then l*double a he.choose U (v.money (word g U)) else 0
  else if awaiting a U then β*p else 0

def reserve (U : Finset V) := v.splitIncome U (v.result (word g U)).l

theorem split_linear (U : Finset V) (t : ℚ) :
    v.splitIncome U t = v.splitIncome U 0+t*(v.splitIncome U 1-v.splitIncome U 0) := by
  unfold splitIncome
  split_ifs <;> ring

theorem available_set :
    ∃ S ⊆ v.qualified,
    sumOver g T (fun _ U => v.reserve U) ≤
      sumOver g T (fun _ U => v.splitIncome U (if word g U ∈ S then β else 0)) := by
  have hi := earn_exact a.clock (fun i => (v.result i).l)
    (fun _ hi => ⟨(v.quote hi).2.2.1,(v.quote hi).2.2.2.1⟩)
    (fun _ U => v.splitIncome U 0) (fun _ U => v.splitIncome U 1-v.splitIncome U 0)
  obtain ⟨S,hs,he⟩ := hi
  exact ⟨S,hs,(sameOver (fun _ _ U _ => v.split_linear U _)).trans_le
    (he.trans_eq (sameOver (fun _ _ U _ => (v.split_linear U _).symm)))⟩

end Board
end Scene
end Season
end Era
end
end R85
