import RP.SF167.Constants
import Mathlib.Combinatorics.Hall.Finite
namespace R67.Convey
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [DecidableEq I] [DecidableEq E] {S B : Finset I}
    {F : Finset E} {w : I → ℚ} {v : I → E → ℚ} {n : ℕ} {i : I} {e : E}


def peak (S : Finset I) (f : I → ℚ) :=
  (insert 0 (S.image f)).max' ⟨_,mem_insert_self ..⟩

omit [DecidableEq I] in
theorem positive (S : Finset I) (f : I → ℚ) : 0 ≤ peak S f :=
  le_max' _ _ (mem_insert_self ..)

omit [DecidableEq I] in
theorem dominates {f : I → ℚ} (hi : i ∈ S) : f i ≤ peak S f :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem f hi))

omit [DecidableEq I] in
theorem maximum {b : ℚ} {f : I → ℚ} (hb : 0 ≤ b) (hf : ∀ i ∈ S,f i ≤ b) :
    peak S f ≤ b := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact hf _ hi

omit [DecidableEq I] in
theorem attained {f : I → ℚ} (h : 0 < peak S f) : ∃ i ∈ S,f i=peak S f := by
  have hm : peak S f ∈ insert 0 (S.image f) := max'_mem _ _
  exact mem_image.mp ((mem_insert.mp hm).resolve_left h.ne')

def index (n : ℕ) (x : ℚ) := ((n:ℚ)*x).floor.toNat

theorem scale_integer (A : Finset ℚ) :
    ∃ n : ℕ,0 < n ∧ ∀ x ∈ A, 0 ≤ x → ∃ k : ℕ,(k:ℚ)=n*x := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨n,hn,hS⟩ := ih
    refine ⟨x.den*n,Nat.mul_pos x.den_pos hn,?_⟩
    intro y hy hh
    rcases mem_insert.mp hy with rfl|hy
    · refine ⟨n*y.num.toNat,?_⟩
      have he : (y.num.toNat:ℚ) = ↑y.num := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hh)
      rw [Nat.cast_mul,Nat.cast_mul,he,← y.den_mul_eq_num]
      ring
    obtain ⟨k,hk⟩ := hS _ hy hh
    exact ⟨x.den*k,by rw [Nat.cast_mul,hk,Nat.cast_mul,mul_assoc]⟩

theorem scaled {x : ℚ} (ht : ∃ k : ℕ,(k:ℚ)=n*x) : (↑(index n x):ℚ)=n*x := by
  obtain ⟨k,hk⟩ := ht
  rw [index,←hk]
  norm_cast

def chips (i : I) (n : ℕ) := ({i} : Finset I) ×ˢ range n
def tray (A : Finset I) (u : I → ℕ) := A.biUnion (fun i => chips i (u i))

theorem in_tray {x : I × ℕ} {u : I → ℕ} :
    x ∈ tray S u ↔ x.1 ∈ S ∧ x.2 < u x.1 := by
  rcases x with ⟨x,n⟩
  simp [tray,chips]

theorem tray_size (A : Finset I) (u : I → ℕ) :
    (tray A u).card = ∑ i ∈ A,u i := by
  have hd : (↑A : Set I).PairwiseDisjoint (fun i => chips i (u i)) := by
    intro i hi j hj hn
    apply disjoint_left.mpr
    intro x hx hy
    simp only [chips,mem_product,mem_singleton] at hx hy
    exact hn (hx.1.symm.trans hy.1)
  rw [tray,card_biUnion hd]
  simp [chips]

theorem tray_cost (hn : ∀ i ∈ S, (↑(index n (w i)):ℚ)=(n:ℚ)*w i) :
    (↑(tray S (fun i => index n (w i))).card:ℚ) = n*∑ i ∈ S,w i := by
  rw [tray_size,Nat.cast_sum,mul_sum]
  exact sum_congr rfl hn
end
end R67.Convey
