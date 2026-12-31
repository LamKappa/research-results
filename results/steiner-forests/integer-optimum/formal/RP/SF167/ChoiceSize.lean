import RP.SF167.BackedBands
import RP.SF167.PortDivide
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band

namespace Bucket
open Net
variable {C : Dial} {y₀ : I → ℚ} {b₀ : I → ℚ} {levels : Finset ℚ} {edges : V × V → ℚ}
def under (y : I → ℚ) (S : Finset I) (j : I → ℕ) (i : I) (l : ℕ) :=
  S.filter fun w => y w ≤ y i ∧ j w % shifts ≠ l

theorem bans (j : I → ℕ) (N : Finset I) (hy : ∀ w ∈ N, 0 ≤ y₀ w) :
    ∃ l < shifts, (∑ w ∈ N with j w % shifts = l, y₀ w) ≤ (∑ w ∈ N, y₀ w)/shifts := by
  let J := fun l => N.filter fun w => j w % shifts = l
  have hd (i) (_ : i < shifts) (l) (_ : l < shifts) (hn : i ≠ l) :
      Disjoint (J i) (J l) :=
    disjoint_left.mpr fun _ hx hy => hn ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  obtain ⟨l,hl,he⟩ := light_class shifts_pos (fun _ _ => filter_subset _ _) hd hy
  exact ⟨l,hl,he⟩

theorem cap_against (j : I → ℕ) (hs : N ⊆ S) (hn : N.Nonempty)
    (hy : ∀ w ∈ N, 0 ≤ y₀ w) :
    ∃ i ∈ N, ∃ l < shifts,
      (∑ w ∈ N \ (under y₀ S j i l ∩ N), y₀ w) ≤ (∑ w ∈ N, y₀ w)/shifts := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ y₀ hn
  obtain ⟨l,hl,he⟩ := bans j N hy
  refine ⟨i,hi,l,hl,?_⟩
  have hh : N \ (under y₀ S j i l ∩ N) = N.filter fun w => j w % shifts = l := by
    ext w
    by_cases hw : w ∈ N
    · simp [under,hw,hs hw,hmax _ hw]
    simp [hw]
  rwa [hh]

abbrev key (S : Finset I) := ↥S × Fin shifts

def names (y : I → ℚ) (S : Finset I) (j : I → ℕ) (e : key S) :=
  under y S j e.1.val e.2.val


def printedBank (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (C : Dial)
    (S : Finset I) (edges : V × V → ℚ) (label : I → ℕ) :=
  ∀ e : key S,∃ q,Nonempty (Sketch g a y₀ u C (names y₀ S label e) q) ∧
     ∀ v : V × V,g.walk univ v.1 v.2 → edges v ≤ q v.1 v.2+2*top C y₀ (names y₀ S label e)

theorem from_print {label : I → ℕ}
    (hp : ∀ i ∈ S,0 < y₀ i) (hu : ∀ i ∈ S,u i ≤ y₀ i)
    (hm : ∀ i ∈ S,∀ x z : Net.Arm,g.within (g.endsAt a (i,x)) (g.endsAt a (i,z)) (C.lamp.M*y₀ i))
    (hc : ∀ v : V × V,g.walk univ v.1 v.2 → edges v ≤ direct g v.1 v.2)
    (hB : printedBank g a y₀ u C S edges label) :
    g.Folded a y₀ u S edges C.lamp (frac C) := by
  refine ⟨hc,?_⟩
  intro T ht d hd htax
  rcases T.eq_empty_or_nonempty with h|hh
  · subst T
    let k := origin g a y₀ u C
    have h₁ : ∀ i ∈ (∅ : Finset I),u i ≤ y₀ i := by simp
    refine ⟨∅,empty_subset _,by simp,k.bands,k.grid,ratio C,k.rates,k.tower h₁ (by simp),?_,?_⟩
    · rw [k.shape.full,show peak y₀ ∅=0 by simp [peak]];exact hd.le
    exact k.listed hc (fun v hv => (hc _ hv).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (top_nn ..))))
  obtain ⟨i,hi,j,hj,hcost⟩ := cap_against label ht hh (fun _ h => (hp _ (ht h)).le)
  let e : key S := (⟨i,ht hi⟩,⟨j,hj⟩)
  let H := names y₀ S label e
  have hs : H ⊆ S := filter_subset _ _
  obtain ⟨q,⟨k⟩,h₁⟩ := hB e
  have h₀ := k.tower (fun _ h => hu _ (hs h)) (fun _ h => hm _ (hs h))
  refine ⟨H ∩ T,inter_subset_right,?_,k.bands,k.grid,_,k.rates,
    h₀.restrict inter_subset_left,?_,k.listed hc h₁⟩
  · apply hcost.trans
    rw [div_le_iff₀' (show (0:ℚ)<shifts from Nat.cast_pos.mpr shifts_pos),
      ←mul_assoc,shifts_Q,one_mul]
  rw [k.shape.full]
  exact peak_le hd.le (fun _ h => (mem_filter.mp h).2.1.trans (htax i hi))

end Bucket

end
end R67.Parcel
