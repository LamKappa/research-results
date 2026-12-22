import RP.SF167.Pivot
import RP.SF167.WrittenLP
namespace R67.Matrix
open Finset RationalLP
noncomputable section
open scoped Classical
variable {E D X : Type}


def Form.real (f : Form X) (z : X → ℝ) :=
  (f.base:ℝ) + (f.terms.map fun t => (t.2:ℝ) * z t.1).sum

def Form.termsOn (f : Form X) := (f.terms.map Prod.fst).toFinset

def RealHolds (R : Rows X) (z : X → ℝ) :=
  ∀ r ∈ R, r.left.real z ≤ r.right.real z

def realCosts (M : Problem E D) : Set ℝ :=
  {c | ∃ z, RealHolds M.rows z ∧ M.minimize.real z=c}

theorem Form.coerce (f : Form X) (z : X → ℚ) :
    f.real (fun i => z i) = (f.eval z:ℝ) := by
  have h (l : List (X × ℚ)) :
      (l.map fun t => (t.2:ℝ) * z t.1).sum =
      (((l.map fun t => t.2*z t.1).sum : ℚ):ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  simp only [real,eval,Rat.cast_add,h]

theorem Form.allowed (f : Form X) :
    Allowed f.termsOn f.real := by
  have h (l : List (X × ℚ)) : Allowed (l.map Prod.fst).toFinset
      (fun z => (l.map fun t => (t.2:ℝ)*z t.1).sum) := by
    induction l with
    | nil => exact Allowed.zero _
    | cons a l ih =>
      simp only [List.map_cons,List.toFinset_cons,List.sum_cons]
      exact ((Allowed.coord _ (mem_insert_self _ _)).mul a.2).add (ih.more (subset_insert _ _))
  exact (Allowed.flat f.base).add (h _)

theorem real_insert {M : Problem E D} {c : ℚ} (hc : c ∈ ValuesOf M) : (c:ℝ) ∈ realCosts M := by
  obtain ⟨z,hz,rfl⟩ := hc
  refine ⟨fun i => z i,?_,M.minimize.coerce z⟩
  intro r hr
  rw [Form.coerce,Form.coerce]
  exact Rat.cast_le.mpr (hz r hr)

theorem real_reduce {M : Problem E D} {c : ℝ} (hc : c ∈ realCosts M) :
    ∃ q ∈ ValuesOf M, (q:ℝ) ≤ c := by
  obtain ⟨z,hz,rfl⟩ := hc
  let l := M.rows
  let r (i : Fin l.length) := l.get i
  let supp i := (r i).left.termsOn ∪ (r i).right.termsOn
  let W := M.minimize.termsOn ∪ univ.biUnion supp
  let f (i : Fin l.length) (x : Id E D → ℝ) := (r i).left.real x - (r i).right.real x
  have ha (i : Fin l.length) : Allowed W (f i) := by
    have hs : supp i ⊆ W := (subset_biUnion_of_mem supp (mem_univ i)).trans subset_union_right
    exact ((r i).left.allowed.more (subset_union_left.trans hs)).sub
      ((r i).right.allowed.more (subset_union_right.trans hs))
  have h1 (i : Fin l.length) : f i z ≤ 0 := sub_nonpos.mpr (hz _ (List.get_mem _ i))
  obtain ⟨v,hv,hp⟩ := descend f ha (M.minimize.allowed.more subset_union_left) z h1
  rw [Form.coerce] at hp
  refine ⟨_,⟨v,?_,rfl⟩,hp⟩
  intro row hr
  obtain ⟨i,he⟩ := List.mem_iff_get.mp hr
  have h : (r i).left.real (fun j => v j) ≤ (r i).right.real (fun j => v j) :=
    sub_nonpos.mp (hv i)
  rw [Form.coerce,Form.coerce] at h
  rw [← he]
  exact Rat.cast_le.mp h
end
end R67.Matrix
