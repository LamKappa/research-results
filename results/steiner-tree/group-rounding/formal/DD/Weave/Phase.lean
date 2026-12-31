import DD.Budget.Region
import DD.Budget.Quotient
import DD.Late.Close
import DD.Early.Identity
/-! One common high/low threshold on the entire population. The finite
nonnegative quadrature is exact at every subset's intensity. It is chosen
without knowing any within-branch decisions or whether a window is used. -/
namespace DD.Weave
open Clock Budget Price Finset KSum Twig
noncomputable section

def InBand (ξ : ℝ) := 0 < ξ ∧ ξ ≤ 1
variable {V ι : Type} [DecidableEq V]
structure Blend (A : World V ι) where
  val : (ℝ → ℝ) →ₗ[ℝ] ℝ
  unit : val (fun _ => 1) = 1
  view : ∀ B ⊆ A.U, val (upto (θ (A.μ B))) = θ (A.μ B)
  le : ∀ f g, (∀ u, InBand u → f u ≤ g u) → val f ≤ val g

theorem blend (A : World V ι) : Nonempty (Blend A) := by
  let J := insert (1:ℝ) (A.U.powerset.image (fun B => θ (A.μ B)))
  have bound (t : ℝ) (ht : t ∈ J) : t ≤ 1 := by
    rcases mem_insert.mp ht with rfl|z
    · exact le_rfl
    obtain ⟨_,_,rfl⟩ := mem_image.mp z
    exact (θ_bounds _).2
  obtain ⟨d,b,z,c,m,l,one,contact⟩ := Sample.build J
  have up : 1 ≤ b := c 1 (mem_insert_self ..)
  have e : b = 1 := le_antisymm (bound b (contact (zero_lt_one.trans_le up))) up
  rw [e] at l one
  refine ⟨d.run,one,?_,?_⟩
  · intro B h
    exact (m _ (mem_insert_of_mem (mem_image_of_mem (fun B => θ (A.μ B))
      (mem_powerset.mpr h)))).trans (max_eq_right (θ_bounds _).1)
  · intro f g o
    let clip (k : ℝ → ℝ) := fun u => if u ≤ 1 then k u else 0
    have fix (k) : d.run k = d.run (clip k) := l _ _ fun _ _ h => (ite_eq_left h).symm
    rw [fix f,fix g]
    apply d.mono
    intro t ht
    dsimp only [clip]; split
    · exact o t ⟨ht,‹_›⟩
    · exact le_rfl

variable (A : World V ι)
def phase (t : BTree V) (ξ : ℝ) (high low : ℝ) :=
  if ξ ≤ A.slice t then high else low

def mass (t : BTree V) (ξ : ℝ) :=
  if Late.inner t then phase A t ξ δ (massLow (A.rate t)) + A.extra t else s

variable {A}
namespace Blend
variable (W : Blend A)
theorem fixed (u : ℝ) : W.val (fun _ => u) = u := by
  simpa only [mul_one,W.unit] using Lin.mul W.val u (fun _ => 1)

theorem price {t : BTree V} (h : A.Region t) (l r : ℝ) :
    W.val (fun ξ => phase A t ξ l r) = A.slice t*l + (1-A.slice t)*r := by
  have e : (fun ξ => phase A t ξ l r) =
      (fun ξ => upto (A.slice t) ξ*l + (1-upto (A.slice t) ξ)*r) := by
    funext ξ;rw [phase,upto];split <;> ring
  have v : W.val (upto (A.slice t)) = A.slice t := W.view _ h.sub
  rw [e,Lin.add,Lin.times,Lin.times,Lin.sub,v,W.fixed]

theorem mass_eq {t : BTree V} (h : A.Region t) : W.val (mass A t) = A.load t := by
  cases t with
  | tip v =>
    rw [h.leaf]
    exact W.fixed _
  | fork v i a j b =>
    let t := BTree.fork v i a j b
    change W.val (fun ξ => phase A t ξ δ (massLow (A.rate t))+A.extra t) = _
    rw [Lin.add,W.price h,W.fixed]
    exact (repr_mass _).symm

theorem constant_le {f : ℝ → ℝ} {a : ℝ} (h : ∀ u, InBand u → a ≤ f u) : a ≤ W.val f :=
  (W.fixed a).symm.trans_le (W.le _ _ h)

end Blend

theorem phase_lower {t : BTree V} (h : A.Region t) (ξ : ℝ) :
    0 ≤ mass A t ξ := by
  rw [mass];split
  · refine add_nonneg ?_ (Δ_pos _)
    rw [phase];split
    · exact δ_pos.le
    · exact le_min h.low_mass (by norm_num [δ₃,s])
  · exact s_bounds.1.le

theorem low_case {t : BTree V} {ξ : ℝ} (b : InBand ξ) (low : A.slice t < ξ) :
    I (A.rate t) < δ ∧ A.extra t = 0 := by
  have small := low.trans_le b.2
  have down : I (A.rate t) < δ := by
    by_contra! z
    exact small.ne (θ_full z)
  exact ⟨down,max_eq_left (sub_nonpos.mpr down.le)⟩

theorem high_case {t : BTree V} (inn : Inner t) {ξ : ℝ}
    (mode : ξ ≤ A.slice t) : mass A t ξ = δ + A.extra t := by
  have m : Late.inner t := by cases t with
    | tip => exact False.elim inn
    | fork => rfl
  rw [mass,ite_eq_left m,phase,ite_eq_left mode]

end
end DD.Weave
