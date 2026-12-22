import RP.Exchange.Costs

/-! All counts use actual purchased edges. In particular, selecting
only some of the spokes of a particular star is allowed. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {d b n : ℕ} (R : Finset (Old d b n)) (A : Finset (Leaf d b n))

theorem local_pieces (i : Arm d b) : (pieces R A i).card ≤ (localLeaves A i).card :=
  (card_le_card (erase_subset _ _)).trans card_image_le

theorem sum_local : (∑ i, (localLeaves A i).card) = A.card :=
  (card_eq_sum_card_fiberwise (s:=A) (t:=univ) (f:=Prod.fst) (fun _ _ => mem_univ _)).symm

theorem sum_pieces : (∑ i, (pieces R A i).card) = (tags R A).card := by
  have h : (univ.biUnion (pieces R A)) = tags R A := by
    ext u
    constructor
    · intro hu
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
      obtain ⟨hn,hh⟩ := mem_erase.mp hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      exact mem_erase.mpr ⟨hn,mem_image_of_mem _ (mem_filter.mp hx).1⟩
    · intro hu
      obtain ⟨hn,hh⟩ := mem_erase.mp hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      exact mem_biUnion.mpr ⟨x.1,mem_univ _,mem_erase.mpr
        ⟨hn,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩⟩
  rw [← h]
  symm
  apply card_biUnion
  intro i _ j _ hij
  apply disjoint_left.mpr
  rintro (_|u) hu hu'
  · exact (mem_erase.mp hu).1 rfl
  obtain ⟨x,hx,he⟩ := mem_image.mp (mem_erase.mp hu).2
  obtain ⟨y,hy,he'⟩ := mem_image.mp (mem_erase.mp hu').2
  exact hij ((mem_filter.mp hx).2.symm.trans ((mark_local R he).1.symm.trans
    ((mark_local R he').1.trans (mem_filter.mp hy).2)))

def touched := A.image Prod.fst
def paidArms := univ.filter fun i => 0 < (pieces R A i).card

theorem paid_sub : paidArms R A ⊆ touched A := by
  intro i hi
  have he := (mem_filter.mp hi).2.trans_le (local_pieces R A i)
  obtain ⟨x,hx⟩ := card_pos.mp he
  exact mem_image.mpr ⟨x,mem_filter.mp hx⟩

theorem missing_arms :
    (tags R A).card + (touched A).card ≤ A.card + (paidArms R A).card := by
  rw [← sum_pieces,← sum_local A,← mul_one (touched A).card,← mul_one (paidArms R A).card,
    ← indicator',← indicator',← sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hn := local_pieces R A i
  by_cases hh : i ∈ touched A
  · obtain ⟨x,hx,hxi⟩ := mem_image.mp hh
    have hc := card_pos.mpr (show (localLeaves A i).Nonempty from ⟨x,mem_filter.mpr ⟨hx,hxi⟩⟩)
    simp only [hh,ite_true,paidArms,mem_filter,mem_univ,true_and]
    split <;> omega
  · simp only [hh,ite_false]
    omega

namespace Diagram
variable (g : Diagram d b n)
def hubs (A : Finset (Leaf d b n)) := A.image g.supplier
def active (A : Finset (Leaf d b n)) :=
  A.filter fun x => ∃ y ∈ A, x ≠ y ∧ g.supplier x = g.supplier y

theorem active_sub : g.active A ⊆ A := filter_subset ..
theorem hubs_active : g.hubs (g.active A) ⊆ g.hubs A := image_mono _ (g.active_sub A)

theorem multiple : 2 * (g.hubs (g.active A)).card ≤ (g.active A).card := by
  let S := g.active A
  have hl : ∀ G ∈ g.hubs S, 2 ≤ (S.filter fun x => g.supplier x = G).card := by
    intro G hG
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hG
    obtain ⟨ha,y,hy,hxy,he⟩ := mem_filter.mp hx
    have hh : y ∈ S := mem_filter.mpr ⟨hy,x,ha,Ne.symm hxy,he.symm⟩
    exact Finset.one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,y,mem_filter.mpr ⟨hh,he.symm⟩,hxy⟩
  have h := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at h
  exact h.trans_eq (card_eq_sum_card_image g.supplier S).symm

theorem restrict_colors {α : Type} (f : Leaf d b n → α)
    (h : ∀ x ∈ g.active A, ∀ y ∈ g.active A, g.supplier x = g.supplier y → f x = f y) :
    ∀ x ∈ A, ∀ y ∈ A, g.supplier x = g.supplier y → f x = f y := by
  intro x hx y hy he
  by_cases hxy : x = y
  · rw [hxy]
  exact h x (mem_filter.mpr ⟨hx,y,hy,hxy,he⟩) y (mem_filter.mpr ⟨hy,x,hx,Ne.symm hxy,he.symm⟩) he

def full (J : Finset (Hub d b)) :=
  (J ×ˢ (univ : Finset (Rail d))).image fun x => g.contact x.1 x.2

theorem full_card (J : Finset (Hub d b)) : (g.full J).card = d*J.card := by
  have hi : Function.Injective (fun x : Hub d b × Rail d => g.contact x.1 x.2) := by
    intro x y h
    exact Prod.ext (by simpa using congrArg g.supplier h)
      (congrArg (fun v : Leaf d b n => v.1.1) h)
  rw [full,card_image_of_injective _ hi,card_product,card_univ,Fintype.card_fin,mul_comm]

theorem full_touched (J : Finset (Hub d b)) : touched (g.full J) = neighbors g.π J := by
  rw [touched,full,image_image];rfl

theorem all_contacts : A ⊆ g.full (g.hubs A) := by
  intro x hx
  exact mem_image.mpr ⟨(g.supplier x,x.1.1),mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩,
    g.located x⟩

theorem contact_count : A.card ≤ d*(g.hubs A).card :=
  (card_le_card (g.all_contacts A)).trans_eq (g.full_card _)

theorem repetitions {m s : ℕ} (h : Expands g.π m s) (hs : (g.hubs A).card ≤ s) :
    A.card ≤ (touched A).card + (g.hubs A).card + (g.hubs A).card/(4*m) := by
  let S := g.full (g.hubs A)
  have hp := h (g.hubs A) hs
  rw [← g.full_card,← g.full_touched] at hp
  have he : touched S ⊆ touched A ∪ touched (S \ A) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    by_cases hh : x ∈ A
    · exact mem_union_left _ (mem_image_of_mem _ hh)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,hh⟩))
  have h₁ := (card_le_card he).trans (card_union_le ..)
  have h₂ : (touched (S \ A)).card ≤ (S \ A).card := card_image_le
  have h₃ : (S \ A).card + A.card = S.card := card_sdiff_add_card_eq_card (g.all_contacts A)
  change S.card ≤ (touched S).card + _ + _ at hp
  omega

end Diagram
end
end Exchange
