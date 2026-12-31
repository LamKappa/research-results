import RP.Ticket.FixPoints

namespace Tickets
open Finset
variable {I : Type} [DecidableEq I] [QCode I] {A : Finset I} {F : Fam I} {f : I → ℚ}
    {i : I} {C X : Finset I} {k d : ℕ}

structure Stage (I : Type) where
  held : Finset I
  bank : I → Fam I

structure Good (A : Finset I) (F : Fam I) (z : Stage I) (n : ℕ) : Prop where
  subset : z.held ⊆ A
  size : ∀ i, (z.bank i).card ≤ n
  cover : ∀ i ∈ z.held, ∀ X ∈ F, i ∈ X → ∃ C ∈ z.bank i, i ∈ C ∧ C ⊆ X
  found : ∀ i ∈ z.held, ∀ C ∈ z.bank i,
       ∃ X ∈ F, C ⊆ X ∧ ∀ j ∈ X \ C, j ∉ z.held

def books (F : Fam I) (k d : ℕ) (i : I) := listAt F k d (k+1) d {i}

def level (k d : ℕ) := recordCount k d (k+1) d

def place (A : Finset I) (B : I → Book I) (f : I → ℚ) (d : ℕ) :=
  finish (total A f B) A.serial (fun _ => frac d)

def screen (A : Finset I) (F : Fam I) (k d : ℕ) (f : I → ℚ) : Stage I :=
  let B := books F k d
  ⟨live A B (place A B f d), fun i => (B i).image Prod.fst⟩

theorem staged (hb : bounded F k) (A : Finset I) (d : ℕ) (f : I → ℚ) :
    Good A F (screen A F k d f) (level k d) := by
  let B := books F k d
  let w := place A B f d
  refine ⟨filter_subset _ _,fun j => card_image_le.trans (list_limit F hb ..),?_,?_⟩
  · intro i _ X hx hi
    obtain ⟨z,hz,hi',ht⟩ :=
      list_contains (d:=d) (m:=d) hb (h:=k+1) (Nat.le_add_left _ _)
        (singleton_subset_iff.mpr hi) hx
    exact ⟨_,mem_image_of_mem Prod.fst hz, singleton_subset_iff.mp hi',ht⟩
  intro i hi C hc
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨s,hs,hkill⟩ := (mem_filter.mp (show i ∈ live A B w from hi)).2.2 _ hz
  refine ⟨z.1 ∪ s,(list_valid hz).2 _ hs,subset_union_left,?_⟩
  intro j hj hj'
  have hjs := (mem_union.mp (mem_sdiff.mp hj).1).resolve_left (mem_sdiff.mp hj).2
  exact hkill _ hjs (mem_filter.mp (show j ∈ live A B w from hj')).2.1

theorem screen_loss (hb : bounded F k) (hd : 0<d) (hf : ∀ i ∈ A, 0 ≤ f i) :
    (∑ i ∈ A \ (screen A F k d f).held,f i) ≤
      (frac d+frac d)*(∑ i ∈ A,f i) := by
  let B := books F k d
  have hw : unitRange (fun _ : I => frac d) := fun _ => ⟨frac_nn d,frac_one hd⟩
  have hl : lawful A F B := fun _ _ _ h => list_valid h
  have hp := finish_built (total A f B) A.serial hw
  apply (lost_le hp.1 (fun _ hi => hp.2 _ (mem_serial.mpr hi)) hf B).trans
  apply (finish_price hw hl A.serial f).trans
  unfold total
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm (frac d+frac d)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (list_price hb hd _ hd _)) (hf _ hi)

end Tickets
