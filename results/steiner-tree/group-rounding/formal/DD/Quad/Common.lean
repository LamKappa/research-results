import DD.Quad.Count
import DD.Quad.Match
import DD.Common
namespace DD.Four
open DD.Price DD.Clock Finset
noncomputable section

theorem forced {D s a b c h k : ℝ} (pos : 0 < s) (salt : s ≤ 1)
    (u : 0 ≤ b) (v : b ≤ 1) (miss : k ≤ 1-a)
    (left : D ≤ a-h) (eq : D*s = (1-s)*k)
    (assoc : (1-a)*(1-b) ≤ s*(1-a-b+c)) : D ≤ c-h*b := by
  have f : D*s ≤ (1-s)*(1-a) := by
    rw [eq];exact mul_le_mul_of_nonneg_left miss (sub_nonneg.mpr salt)
  apply le_of_mul_le_mul_left _ pos
  linarith only [mul_le_mul_of_nonneg_right f (sub_nonneg.mpr v),assoc,
    mul_le_mul_of_nonneg_left left (mul_nonneg pos.le u)]

variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V}
    {x : ι → ℝ} {A X : Finset V} {a b : V} {t : ℝ}

/-- Pointwise residual of an opening layer when all clocks covering X
are reserved. The event g may use any subset of the clocks. -/
theorem common_open (h : Twig.Rates J G x A)
    (sub : X ⊆ A) (ha : a ∈ X) (hb : b ∈ X) (ht : 0 ≤ t)
    (g : Finset V → ℝ) (mono : Antitone g)
    (zero : ∀ S, Disjoint X S → g S = 1)
    (unit : 0 ≤ avg J G x t A g ∧ avg J G x t A g ≤ 1) :
    deficit (mu J G x X) * (t*decay 2 t) ≤
      avg J G x t A (fun S => clear {a,b} S * g S) - q t^2 * avg J G x t A g := by
  have ca := h.toCover
  have pair : ({a,b} : Finset V) ⊆ X := by simp [insert_subset_iff,ha,hb]
  have z : ∀ S, Disjoint X S → clear {a,b} S = 1 :=
    fun _ d => ite_eq_left (d.mono_left pair)
  have assoc := full_clocks ca ht (clear_anti {a,b}) mono z zero
  have ne : X.Nonempty := ⟨a,ha⟩
  have p1 := (intensity_bounds ca ne sub).1
  have occ : deficit (mu J G x X) ≤ sigma J G x X :=
    max_le p1 (by linarith only [h.rows X sub ne])
  have p2 : decay 2 t ≤ 1 - avg J G x t A (clear {a,b}) :=
    (decreases (by norm_num : (1:ℝ) ≤ 2) ht).trans
      (miss_chance ca ht (sub ha) (mem_insert_self ..))
  have pair2 : decay 2 t = decay 1 t ^ 2 := by rw [pow_two,←decay_add];norm_num
  let D := decay (2-sigma J G x X) t - decay 2 t
  have le : deficit (mu J G x X)*(t*decay 2 t) ≤ D := by
    have p := tangent 2 (2-sigma J G x X) t
    unfold D
    linarith only [p,mul_le_mul_of_nonneg_right occ (mul_nonneg ht (decay_pos 2 t).le)]
  apply le.trans
  refine forced (decay_pos (sigma J G x X) t) (decay_le p1 ht) unit.1 unit.2 p2 ?_ ?_ assoc
  · rw [pair_clear ca (sub ha) (sub hb)]
    unfold excess D
    rw [mu_pair ca (sub ha) (sub hb),pair2]
    have w := decreases (sub_le_sub_left (sigma_anti (G:=G) h.nonneg pair) 2) ht
    linarith only [w]
  · unfold D
    rw [sub_mul,←decay_add,sub_add_cancel]
    ring

theorem common_clear (h : Twig.Rates J G x A)
    (sub : X ⊆ A) (ha : a ∈ X) (hb : b ∈ X)
    {Y : Finset V} (s : Y ⊆ X) {t : ℝ} (ht : 0 ≤ t) :
    deficit (mu J G x X) * (t*decay 2 t) ≤
      avg J G x t A (clear ({a,b} ∪ Y)) - q t^2 * avg J G x t A (clear Y) := by
  have e : clear ({a,b} ∪ Y) = fun S => clear {a,b} S * clear Y S := by
    funext S
    simp only [clear,disjoint_union_left]
    by_cases w : Disjoint ({a,b} : Finset V) S <;> by_cases k : Disjoint Y S <;>
      simp only [w,k,ite_true,ite_false,true_and,false_and,one_mul,zero_mul]
  rw [e]
  exact common_open h sub ha hb ht (clear Y) (clear_anti Y)
    (fun _ d => ite_eq_left (d.mono_left s)) (clear_unit h.nonneg ht A Y)

/-- (7), valid even below the third and fourth marks. -/
theorem base_credit {M : ℝ} (l : 69/50 ≤ M) : 4/3 * Δ M ≤ deficit M * Price.G 2 := by
  have w := Δ_bound l
  have p : 0 ≤ deficit M := le_max_left ..
  change Δ M ≤ 8/100*deficit M at w
  linarith only [w,p,mul_le_mul_of_nonneg_left G2.1.le p]
end
end DD.Four
