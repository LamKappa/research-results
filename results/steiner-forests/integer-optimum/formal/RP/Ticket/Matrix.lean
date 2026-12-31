import RP.Ticket.Literal
import RP.SF167.PortMasks
import RP.SF167.Cographic
namespace Tickets
open Finset R67

variable {I D : Type} [DecidableEq I] [QCode I] [Fintype D] [DecidableEq D] [QCode D]
    {A S : Finset I} {r : I → Mask D} {z : Selection I} {k d : ℕ} {i : I}

def col (A : Finset I) (r : I → Mask D) (j : D) :=
  A.filter fun i => r i j ≠ 0

def fields (A : Finset I) (r : I → Mask D) : Fam I :=
  univ.image (col A r)

def small (A : Finset I) (r : I → Mask D) (k : ℕ) := ∀ j, (col A r j).card ≤ k

omit [QCode I] [DecidableEq D] [QCode D] in
theorem field_width (h : small A r k) : bounded (fields A r) k := by
  intro X hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact h j

def named (A : Finset I) (r : I → Mask D) (z : Selection I) :=
  channel univ (col A r) z

omit [QCode I] [Fintype D] [DecidableEq D] [QCode D] in
theorem point_column (hs : S ⊆ A) (r : I → Mask D) (g : I → Bit) (j : D) :
    (∑ i ∈ col A r j, if i ∈ S then g i else 0) =
    (∑ i ∈ S,g i • r i) j := by
  have h : (∑ i ∈ S, g i • r i) j = ∑ i ∈ A, if i ∈ S then g i * r i j else 0 := by
    rw [sum_apply,←sum_filter]
    have he : (A.filter fun i => i ∈ S)=S := by
      ext i
      exact mem_filter.trans ⟨And.right,fun hi => ⟨hs hi,hi⟩⟩
    rw [he]
    exact sum_congr rfl fun i _ => rfl
  rw [h,col,sum_filter]
  apply sum_congr rfl
  intro i _
  rcases bit_cases (r i j) with hc|hc <;> simp [hc]

omit [QCode I] in
theorem faithful_set (hu : Useful A (fields A r) z k) (hs : S ⊆ z.kept) :
    ∀ x ∈ rows r S, (∀ d ∈ S.biUnion (named A r z), x d=0) → x=0 := by
  intro x hx hh
  obtain ⟨g,rfl⟩ := mem_rows_iff.mp hx
  let y : I → Bit := fun i => if i ∈ S then g i else 0
  have hw : ∀ j, (∑ i ∈ col A r j, y i) = (∑ i ∈ S,g i • r i) j :=
    point_column (hs.trans hu.subset) r g
  have h0 : ∀ i, i ∉ S → y i=0 := fun i hi => ite_eq_right hi
  have hf := decoded (f:=col A r) (Y:=univ) hu hs y h0
    (fun j hj => (hw j).trans (hh j hj))
  funext j
  exact (hw j).symm.trans (hf j (mem_univ _))

omit [QCode I] in
theorem coupled (hu : Useful A (fields A r) z k) (hs : S ⊆ z.kept) :
    R67.Port.Resolves (S.biUnion (named A r z)) (S.image r) := by
  have he : rows id (S.image r) ≤ rows r S := by
    apply rows_le.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact row_mem _ hi
  exact fun x hx => faithful_set hu hs x (he hx)

def menu (A : Finset I) (r : I → Mask D) (k d : ℕ) :=
  schedule A (fields A r) k d

/-- The declared output of the uniform list algorithm. No hidden input
witnesses are given. The size bound here concerns only the returned offers. -/
theorem all_subsets (h : small A r k) (hd : 0<d) :
    let L := menu A r k d
    L.length = 1 + A.card*(2*d)^2 ∧
    (∀ i ∈ A, count L i ≤ (L.length : ℚ) / d) ∧
    ∀ z ∈ L, z.kept ⊆ A ∧
      (∀ i ∈ z.kept, (named A r z i).card ≤ width k (2*d) ∧
          ∀ j ∈ named A r z i,r i j ≠ 0) ∧
      ∀ S ⊆ z.kept, R67.Port.Resolves (S.biUnion (named A r z)) (S.image r) := by
  intro L
  refine ⟨schedule_length ..,?_,?_⟩
  · intro i hi
    simpa only [L,menu,frac,←mul_div_assoc,mul_one] using schedule_rate (field_width h) hd A hi
  intro z hz
  have hu := schedule_useful (field_width h) A d z hz
  refine ⟨hu.subset,?_,fun _ h => coupled hu h⟩
  intro i hi
  refine ⟨request_bound (f:=col A r) (Y:=univ) hu hi,?_⟩
  intro j hj
  have hj' := request_member (f:=col A r) (Y:=univ) hu hi hj
  exact (mem_filter.mp hj'.2).2

end Tickets
