import Word3.GeomEnergy
import Mathlib.Tactic.Module

/-!
Geometry used by a finite diagonal price. A price on the last tangent cone
will be obtained from a compatible spectral placement. Repeated points are
allowed throughout. Only the displayed set inequalities and the simultaneous
midpoint inequality are used in the flat triangle argument.
-/

noncomputable section
namespace Word3.Geom
open scoped Classical

structure Price (X : Type*) [MetricSpace X] where
  cost : Finset X → ℝ
  mono : ∀ {A B}, A ⊆ B → cost A ≤ cost B
  pair : ∀ x y, cost {x, y} = dist x y
  triangle : ∀ x y z, 2 * cost {x, y, z} ≤ dist x y + dist y z + dist z x
  join : ∀ {A B C : Finset X}, C.Nonempty → C ⊆ A → C ⊆ B → cost (A ∪ B) + cost C ≤ cost A + cost B
  mid : ∀ {A B C : Finset X}, C.Nonempty →
    (∀ z ∈ C, ∃ x ∈ A, ∃ y ∈ B, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2) →
    2 * cost C ≤ cost A + cost B

namespace Price
variable {X : Type*} [MetricSpace X] (P : Price X)

theorem single (x : X) : P.cost {x} = 0 := by simpa using P.pair x x

theorem diameter {A : Finset X} {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    dist x y ≤ P.cost A := by
  rw [← P.pair]
  exact P.mono (by simp [Finset.insert_subset_iff, hx, hy])

private def chain (V : ℕ → Finset X) : ℕ → Finset X
  | 0 => V 0
  | n + 1 => chain V n ∪ (V n ∪ V (n+1))

omit [MetricSpace X] in
private theorem chain_first (V : ℕ → Finset X) (n : ℕ) : V 0 ⊆ chain V n := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact ih.trans (Finset.subset_union_left)

omit [MetricSpace X] in
private theorem chain_last (V : ℕ → Finset X) (n : ℕ) : V n ⊆ chain V n := by
  cases n with
  | zero => exact Finset.Subset.refl _
  | succ n => exact Finset.subset_union_right.trans Finset.subset_union_right

/-- Overlapping consecutive copies have a shared face of known cost. If the
first and last copies are far apart, a two-copy upper bound must also pay
for the translation length. -/
theorem strip (V : ℕ → Finset X) (p : ℕ → X) (hp : ∀ n, p n ∈ V n)
    {m d b : ℝ} (hlo : ∀ i, m ≤ 2 * P.cost (V i))
    (hhi : ∀ i, 2 * P.cost (V i ∪ V (i+1)) ≤ b)
    (hd : ∀ n : ℕ, 2 * dist (p 0) (p n) = n * d) : m + d ≤ b := by
  have H (n : ℕ) : 2 * P.cost (chain V n) ≤ 2 * P.cost (V 0) + n * (b-m) := by
    induction n with
    | zero => simp [chain]
    | succ n ih =>
      have hj := P.join ⟨p n, hp n⟩ (chain_last V n)
        (show V n ⊆ V n ∪ V (n+1) from Finset.subset_union_left)
      rw [chain, Nat.cast_succ]
      linarith only [hj, hhi n, hlo n, ih]
  by_contra! hh
  have ht : 0 < d - (b-m) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * P.cost (V 0) / (d - (b-m)))
  have hl := P.diameter (chain_first V n (hp 0)) (chain_last V n (hp n))
  linarith only [(div_lt_iff₀ ht).mp hn, hd n, hl, H n]

end Price

abbrev Vec := ℝ × ℝ

def Up (v : Vec) : Prop := 0 ≤ v.2

theorem up_zero : Up 0 := le_rfl

theorem Up.add {x y : Vec} (hx : Up x) (hy : Up y) : Up (x+y) := add_nonneg hx hy

theorem Up.smul {x : Vec} (hx : Up x) {t : ℝ} (ht : 0 ≤ t) : Up (t • x) :=
  mul_nonneg ht hx

/-- No non-degeneracy or choice of orthogonal coordinates is needed.
The quadratic form may vanish on non-zero directions. -/
structure Chart (X : Type*) [MetricSpace X] where
  atPoint : Vec → X
  sq : Vec → ℝ
  homogeneous : ∀ t : ℝ, ∀ x, sq (t • x) = t ^ 2 * sq x
  dist_sq : ∀ x y, Up x → Up y → dist (atPoint x) (atPoint y) ^ 2 = sq (x-y)

namespace Chart
variable {X : Type*} [MetricSpace X] (F : Chart X) (P : Price X)

theorem scale_dist {x y p q : Vec} (hx : Up x) (hy : Up y) (hp : Up p) (hq : Up q)
    {t : ℝ} (ht : 0 ≤ t) (he : x-y = t • (p-q)) :
    dist (F.atPoint x) (F.atPoint y) = t * dist (F.atPoint p) (F.atPoint q) := by
  have h1 := F.dist_sq x y hx hy
  rw [he, F.homogeneous, ← F.dist_sq p q hp hq, ← mul_pow] at h1
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).mp h1

theorem midpoint {x y z : Vec} (hx : Up x) (hy : Up y) (he : z = (1/2:ℝ) • (x+y)) :
    dist (F.atPoint x) (F.atPoint z) = dist (F.atPoint x) (F.atPoint y) / 2 ∧
    dist (F.atPoint z) (F.atPoint y) = dist (F.atPoint x) (F.atPoint y) / 2 := by
  subst z
  have hz := (hx.add hy).smul (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [show dist (F.atPoint x) (F.atPoint y) / 2 = (1/2:ℝ) * dist (F.atPoint x) (F.atPoint y) by ring]
  constructor
  · apply F.scale_dist hx hz hx hy (show (0:ℝ) ≤ 1/2 by norm_num)
    module
  · apply F.scale_dist hz hy hx hy (show (0:ℝ) ≤ 1/2 by norm_num)
    module

def frame (K : Finset Vec) (z : Vec) (t : ℝ) : Finset X :=
  K.image fun k => F.atPoint (z + t • k)

def step (K : Finset Vec) (v : Vec) : Finset Vec := K ∪ K.image (fun k => v+k)

structure Good (K : Finset Vec) : Prop where
  zero : 0 ∈ K
  upper : ∀ k ∈ K, Up k

theorem Good.step_good {K : Finset Vec} (hk : Good K) {v : Vec} (hv : Up v) :
    Good (step K v) := by
  refine ⟨Finset.mem_union_left _ hk.zero, ?_⟩
  intro k h
  rcases Finset.mem_union.mp h with h | h
  · exact hk.upper k h
  · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
    exact hv.add (hk.upper l hl)

theorem Good.origin {K : Finset Vec} (hk : Good K) (F : Chart X) (z : Vec) (t : ℝ) :
    F.atPoint z ∈ F.frame K z t :=
  Finset.mem_image.mpr ⟨0,hk.zero,by simp⟩

def Lower (K : Finset Vec) (m : ℝ) : Prop :=
  ∀ z : Vec, Up z → ∀ t : ℝ, 0 ≤ t → t * m ≤ P.cost (F.frame K z t)

theorem lower_start : F.Lower P {0} 0 := by
  intro z _ t _
  simp [frame, P.single]

theorem lower_step {K : Finset Vec} {v : Vec} (hk : Good K) (hv : Up v)
    {m : ℝ} (hm : F.Lower P K m) :
    F.Lower P (step K v) (m + dist (F.atPoint 0) (F.atPoint v)) := by
  intro z hz t ht
  let u (i : ℕ) := (1/2:ℝ) • z + ((i:ℝ)*(t/2)) • v
  have hu (i : ℕ) : Up (u i) := (hz.smul (by norm_num : (0:ℝ) ≤ 1/2)).add
    (hv.smul (show 0 ≤ (i:ℝ)*(t/2) by positivity))
  let V (i : ℕ) := F.frame K (u i) (t/2)
  let p (i : ℕ) := F.atPoint (u i)
  have hp (i : ℕ) : p i ∈ V i := hk.origin F _ _
  rw [mul_add]
  apply P.strip V p hp
  · intro i
    have h := hm (u i) (hu i) (t/2) (by positivity)
    unfold V
    linarith only [h]
  · intro i
    let r := ((i:ℝ)*t) • v
    have hr : Up r := hv.smul (by positivity)
    have hh : 2 * P.cost (V i ∪ V (i+1)) ≤
        P.cost (F.frame (step K v) z t) + P.cost {F.atPoint r} := by
      apply P.mid ⟨_, Finset.mem_union_left _ (hp i)⟩
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨k,hk',rfl⟩ := Finset.mem_image.mp hq
        refine ⟨_,Finset.mem_image.mpr ⟨k, Finset.mem_union_left _ hk', rfl⟩,
          _,Finset.mem_singleton_self _, F.midpoint (hz.add ((hk.upper k hk').smul ht)) hr ?_⟩
        dsimp only [u,r]
        module
      · obtain ⟨k,hk',rfl⟩ := Finset.mem_image.mp hq
        have he : v+k ∈ step K v :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,hk',rfl⟩)
        refine ⟨_,Finset.mem_image.mpr ⟨v+k, he, rfl⟩,_,Finset.mem_singleton_self _,
          F.midpoint (hz.add ((hv.add (hk.upper k hk')).smul ht)) hr ?_⟩
        dsimp only [u,r]
        rw [Nat.cast_succ]
        module
    simpa only [P.single, add_zero] using hh
  · intro n
    have he : u 0 - u n = ((n:ℝ)*(t/2)) • ((0:Vec)-v) := by
      dsimp only [u]
      rw [Nat.cast_zero]
      module
    unfold p
    rw [F.scale_dist (hu 0) (hu n) up_zero hv (show 0 ≤ (n:ℝ)*(t/2) by positivity) he]
    ring

end Chart
end Word3.Geom
