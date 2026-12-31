import DD.Budget.Time
import DD.Budget.Average
/-! Composition with a clock law. Only the mask dimension is finite.
The interchange here is a finite algebraic identity. -/
namespace DD.Budget.World
open Finset Clock Price
noncomputable section
variable {V I : Type} [DecidableEq V] (a : World V I)
variable {f g : Finset V → ℝ}

def total (l : (ℝ → ℝ) →ₗ[ℝ] ℝ) : (Finset V → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun f => l (fun t => a.mean t f)
  map_add' := fun f g => by simp only [map_add,Lin.add]
  map_smul' := fun r f => by
    simp only [map_smul,RingHom.id_apply,smul_eq_mul,Lin.mul]

def first := a.total early
def last := a.total late

theorem expand (l : (ℝ → ℝ) →ₗ[ℝ] ℝ) (f : Finset V → ℝ) :
    a.total l f = ∑ B ∈ a.U.powerset, coeff f B * l (decay (a.μ B)) := by
  change l (fun t => ∑ B ∈ a.U.powerset, coeff f B * decay (a.μ B) t) = _
  rw [Lin.sum l _ (fun B t => coeff f B * decay (a.μ B) t)]
  exact sum_congr rfl fun B _ => Lin.mul l _ _

theorem move {T : Type} (l : (ℝ → ℝ) →ₗ[ℝ] ℝ) (W : (T → ℝ) →ₗ[ℝ] ℝ)
    (r : T → Finset V → ℝ) :
    W (fun k => a.total l (r k)) = a.total l (fun S => W (fun k => r k S)) := by
  simp only [expand]
  rw [Lin.sum W _ (fun B k => coeff (r k) B * l (decay (a.μ B)))]
  refine sum_congr rfl fun B _ => ?_
  rw [Lin.times];unfold coeff;simp only [Lin.sum,Lin.mul]

theorem total_ext (l : (ℝ → ℝ) →ₗ[ℝ] ℝ) (eq : ∀ S ⊆ a.U, f S = g S) :
    a.total l f = a.total l g :=
  congrArg l (funext fun _ => a.cut eq)

theorem day_pay (z : f ∅ = 0) :
    a.first f = value a.J a.G a.x f a.U - future a.J a.G a.x f a.U Price.cut :=
  early_price (split_time a.rates.toCover (Subset.refl _) z Price.cut)

theorem night_pay (z : f ∅ = 0) :
    a.last f = future a.J a.G a.x f a.U Price.cut :=
  late_price (evaluate a.rates.toCover (Subset.refl _) z Price.cut)

theorem phase (z : f ∅ = 0) :
    value a.J a.G a.x f a.U = a.first f + a.last f := by
  rw [a.day_pay z,a.night_pay z,sub_add_cancel]

theorem day_le (h : ∀ S ⊆ a.U, f S ≤ g S) : a.first f ≤ a.first g := by
  let C := ∑ S ∈ a.U.powerset, (g S-f S)
  have upper (t : ℝ) (pt : 0 ≤ t) : a.mean t (fun S => g S-f S) ≤ C := by
    rw [←a.const t C]
    refine a.lower pt fun S sub => single_le_sum
      (f:=fun X => g X - f X)
      (fun X hx => sub_nonneg.mpr (h _ (mem_powerset.mp hx))) (mem_powerset.mpr sub)
  refine early_le (c:=C) (f:=fun t => a.mean t f) (g:=fun t => a.mean t g) ?_
  intro t ht
  rw [←Lin.sub]
  exact ⟨a.lower ht.1.le h,upper t ht.1.le⟩

theorem night_le (f0 : f ∅ = 0) (g0 : g ∅ = 0) (h : ∀ S ⊆ a.U, f S ≤ g S) :
    a.last f ≤ a.last g := by
  rw [a.night_pay f0,a.night_pay g0]
  exact future_mono a.rates.toCover (Subset.refl _) f0 g0 cut_pos.le h

theorem last_miss {B : Finset V} (sub : B ⊆ a.U) (ne : B.Nonempty) :
    a.last (unmarked B) = Price.I (a.μ B) := by
  have pos : 0 < a.μ B := zero_lt_one.trans_le (a.rates.toCover.lower sub ne)
  change late (fun t => a.mean t (unmarked B)) = _
  simp only [a.miss _ sub]
  exact late_price (I_formula pos)

theorem one {i : V} (hi : i ∈ a.U) : a.μ {i} = 1 := a.rates.full _ hi

theorem last_one {i : V} (hi : i ∈ a.U) : a.last (unmarked {i}) = Price.s := by
  rw [a.last_miss (singleton_subset_iff.mpr hi) (singleton_nonempty _),a.one hi]
  rw [Price.I,div_one];exact p_cut

end
end DD.Budget.World
