import DD.Triad
import DD.Linear
import DD.Group
import DD.Reduce.Cap

namespace DD.Reduce
open KSum Finset Clock Twig
noncomputable section
variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V}
    {x : ι → ℝ} {A : Finset V} {R a b w : ℝ} {u v : V}

def token (u v : V) (w b : ℝ) (Y : Finset V) :=
  w*missed u Y + b*(missed u Y - missed u Y * missed v Y)

theorem token_rate (rates : Twig.Rates J G x A) (hu : u ∈ A) (hv : v ∈ A)
    (w b : ℝ) :
    value J G x (token u v w b) A = w + b*(1-1/mu J G x {u,v}) := by
  unfold token
  rw [value_add,value_scale,value_scale,value_sub,value_single rates.toCover hu,
    value_pair rates.toCover hu hv, mul_one]

theorem leaf_rate (rates : Twig.Rates J G x A) (hu : u ∈ A) (hv : v ∈ A)
    (hr : 0 ≤ R) (hw : 0 ≤ w) (hb : 0 ≤ b) :
    value J G x (due R (.tip u) w v b) A ≤ w + b*(1-1/mu J G x {u,v}) := by
  rw [←token_rate rates hu hv]
  refine univ_mono rates.toCover ?_ (due_empty v hr trivial hw hb) (by simp [token,missed])
  intro Y _
  by_cases m : u ∈ Y
  · apply (min_le_right ..).trans
    change ask R Y (.tip u) w + fee Y v b ≤ _
    have z := ask_le R Y (.tip u) w
    rw [BTree.cost,zero_add] at z
    by_cases n : v ∈ Y <;> simpa [fee,token,missed,m,n] using
      (show ask R Y (.tip u) w ≤ w from z)
  · apply (min_le_left ..).trans
    simp [table,m,Port.edge,token,missed]

theorem leaf_small (rates : Twig.Rates J G x A) (hu : u ∈ A) (hv : v ∈ A)
    (hr : 0 ≤ R) (hw : 0 ≤ w) (hb : 0 ≤ b) (limit : 10*b ≤ 3*w) :
    value J G x (due R (.tip u) w v b) A ≤ beta*w := by
  apply (leaf_rate rates hu hv hr hw hb).trans
  have h := rates.toCover
  have t := pair_bounds h hu hv
  have e : 1-1/mu J G x {u,v} ≤ 1/2 := by
    rw [mu_pair h hu hv]
    have l : 0 < 2-sigma J G x {u,v} := by linarith [t.2]
    have u : 1/2 ≤ 1/(2-sigma J G x {u,v}) := by
      rw [le_div_iff₀ l]; linarith [t.1]
    linarith
  have le := mul_le_mul_of_nonneg_left e hb
  unfold beta
  linarith

theorem leaf_drop (rates : Twig.Rates J G x A) (hu : u ∈ A) (hv : v ∈ A)
    (hr : 0 ≤ R) (hw : 0 ≤ w) (hb : 0 ≤ b) (near : b ≤ w)
    (m : mu J G x {v,u} ≤ 69/50) :
    value J G x (due R (.tip u) w v b) A ≤ beta*w := by
  apply (leaf_rate rates hu hv hr hw hb).trans
  have e : mu J G x {u,v} = mu J G x {v,u} := by rw [Finset.pair_comm]
  rw [e]
  have l := rates.toCover.lower (S:={v,u}) (by simp [insert_subset_iff,hu,hv]) (insert_nonempty ..)
  have y : 1-1/mu J G x {v,u} ≤ 277/1000 := by
    have p : 0 < mu J G x {v,u} := by linarith
    have q : 723/1000 ≤ 1/mu J G x {v,u} := by
      rw [le_div_iff₀ p]
      linarith only [m]
    linarith
  have le := mul_le_mul_of_nonneg_left y hb
  unfold beta
  linarith
end
end DD.Reduce
