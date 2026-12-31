import BOne.ConeRadial

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! Insertion on a segment. The conditioning set may have repeated
origins after passing from a list to its finite image. -/
variable {K X : Type} [Field K] [MetricSpace X] (A : Prices.Atlas K X)

def attach (S : Finset X) (x : X) : Option S → X
  | none => x
  | some y => y.val

theorem attach_cost (S : Finset X) (x : X) :
    A.price (attach S x) 2 = Diagonal.cost A (insert x S) := by
  rw [←Diagonal.diagonal]
  suffices (univ.image (attach S x)) = insert x S by rw [this]
  ext a
  constructor
  · intro h
    obtain ⟨_ | y,_,rfl⟩ := mem_image.mp h
    · exact mem_insert_self ..
    exact mem_insert_of_mem y.2
  intro h
  rcases mem_insert.mp h with rfl|hy
  · exact mem_image_of_mem _ (mem_univ none)
  exact mem_image_of_mem (attach S x) (mem_univ (some (⟨a,hy⟩:S)))

theorem interpolate (S : Finset X) (x y z : X) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : dist x z = t * dist x y) (hy : dist z y = (1-t)*dist x y) :
    Diagonal.cost A (insert z S) ≤
      (1-t)*Diagonal.cost A (insert x S) + t*Diagonal.cost A (insert y S) := by
  rw [←attach_cost,←attach_cost,←attach_cost]
  refine A.chord ht hu ?_ ?_ _
  · rintro (_ | i)
    · exact hx
    simp [attach]
  rintro (_ | i)
  · exact hy
  simp [attach]

theorem insert_free {S : Finset X} {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (z : X)
    (h1 : dist x z = t*dist x y) (h2 : dist z y = (1-t)*dist x y) :
    Diagonal.cost A (insert z S) = Diagonal.cost A S := by
  have q := interpolate A S x y z ht hu h1 h2
  rw [insert_eq_of_mem hx,insert_eq_of_mem hy] at q
  exact le_antisymm (q.trans_eq (by ring)) (Diagonal.mono_cost A (subset_insert _ _))

def Reach (S : Finset X) (z : X) := ∃ x ∈ S, ∃ y ∈ S, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    dist x z = t*dist x y ∧ dist z y = (1-t)*dist x y

theorem Reach.of_mem {S : Finset X} {z : X} (h : z ∈ S) : Reach S z :=
  ⟨z,h,z,h,0,le_rfl,zero_le_one,by simp,by simp⟩

theorem absorb {S U : Finset X} (h : ∀ z ∈ U, Reach S z) :
    Diagonal.cost A (S ∪ U) = Diagonal.cost A S := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U _ ih =>
    obtain ⟨x,hx,y,hy,t,ht,hu,h1,h2⟩ := h i (mem_insert_self _ _)
    rw [union_insert,insert_free A (mem_union_left U hx) (mem_union_left U hy) ht hu i h1 h2]
    exact ih (fun z hz => h z (mem_insert_of_mem hz))

variable (T : ConeData X)

theorem Reach.scaled {S : Finset X} {z : X} {s t : ℝ} (h0 : T.vertex ∈ S)
    (h1 : T.scale s z ∈ S) (hs : 0 < s) (ht : 0 < t) (hle : t ≤ s) :
    Reach S (T.scale t z) :=
  ⟨T.vertex,h0,_,h1,t/s,div_nonneg ht.le hs.le,(div_le_one hs).mpr hle,
    factor T ht hs hle z⟩

end BOne.Radial
