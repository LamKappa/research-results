import Word3.OrbitTable

/-!
Deleting nonfree words and large header fibres. The capacity is expressed
using actual finite space sizes, with one rounding-independent saving in
the number of discarded pairs.
-/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped Classical BigOperators

variable {G H A B T : Type*} [Fintype G] [DecidableEq G] {k : ℕ}
variable (p : ℕ) [Fact p.Prime] [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
variable [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) B]
variable [DecidableEq H] [DecidableEq A] [DecidableEq B] [DecidableEq T]
variable [Fintype H] [Fintype A] [Fintype B]
variable (P : G → H) (R : G × Slot → A) (U : G × Slot → B)

def capacity (H A B : Type*) [Fintype H] [Fintype A] [Fintype B] :=
  5120000 * Fintype.card (A × H × B)

def heavy (cap : ℕ) : Finset H := univ.filter fun a => cap < (fiber p P a).card

theorem heavy_count (cap : ℕ) :
    (heavy p P cap).card * cap ≤ Fintype.card (Word G) := by
  have hc : (∑ a : H, (fiber p P a).card) = Fintype.card (Word G) := by
    simpa only [fiber,card_univ] using (card_eq_sum_card_fiberwise
      (s:=univ) (t:=univ) (f:=header p P) (fun _ _ => mem_univ _)).symm
  rw [←hc,←smul_eq_mul,←sum_const]
  exact (sum_le_sum (fun a ha => (mem_filter.mp ha).2.le)).trans
    (sum_le_sum_of_subset (subset_univ _))

def forbidden (A B : Type*) [Fintype A] [Fintype B] : Finset (Values H A B) :=
  univ.filter (fun u => stem u ∈ heavy p P (capacity H A B))

theorem forbidden_bound (A B : Type*) [Fintype A] [Fintype B] :
    5120000 * (forbidden p P A B).card ≤ Fintype.card (Word G) := by
  let F (v : Values H A B) := (stem v,v.1.2,v.2)
  have hf : Function.Injective F := by
    rintro ⟨⟨h,a⟩,b⟩ ⟨⟨h',a'⟩,b'⟩ he
    simp only [F,stem,Prod.mk.injEq] at he
    obtain ⟨he,rfl,rfl⟩ := he
    rw [add_right_cancel he]
  have hh : (forbidden p P A B).card ≤
      ((heavy p P (capacity H A B)) ×ˢ (univ : Finset (A × H × B))).card := by
    apply card_le_card_of_injOn F _ hf.injOn
    exact fun x hx => mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
  rw [card_product,card_univ] at hh
  refine (Nat.mul_le_mul_left 5120000 hh).trans ?_
  rw [mul_left_comm]
  exact heavy_count p P _

theorem admitted_lower (D : Design G k) (hd : GoodDesign D)
    (hk : 512 ≤ k) (hN : Fintype.card G = 192632*k)
    (s : Layout G k) (h : loss p P R false s + loss p P U true s ≤ 200) :
    Fintype.card (Word G) ≤ 1280000 * (admitted p P R U D.1 (capacity H A B) s).card := by
  let V := rawPairs p P R U s
  let W := admitted p P R U D.1 (capacity H A B) s
  let bad := V.filter (fun x => ¬Free D.1 (selected p P R U s x))
  have hcover : V ⊆ W ∪ bad ∪ forbidden p P A B := by
    intro x hx
    by_cases hf : Free D.1 (selected p P R U s x)
    · by_cases hl : Light p P (capacity H A B) (selected p P R U s x)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hf,hl⟩))
      · apply mem_union_right
        exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by
          rw [←selected_header p P R U s x hx]
          exact not_le.mp hl⟩⟩
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hf⟩))
  have hb : bad.card ≤ (univ.filter (fun w : Word G => ¬Free D.1 w)).card := by
    apply card_le_card_of_injOn (selected p P R U s)
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · exact (selected_inj p P R U s).mono (filter_subset _ _)
  have hu : V.card ≤ W.card + bad.card + (forbidden p P A B).card := by
    refine (card_le_card hcover).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add_right (card_union_le _ _) _
  have hv := rawPairs_lower p P R U s hk hN h
  have hf := free_bound D hd
  have hc := forbidden_bound p P A B
  change Fintype.card (Word G) ≤ 640000 * V.card at hv
  change Fintype.card (Word G) ≤ 1280000 * W.card
  omega

abbrev Numeric (T H A B : Type*) := T × Values H A B

def anchors (D : Design G k) (tag : Tag k ↪ T) : Finset (Numeric T H A B) :=
  univ.biUnion fun t => (admitted p P R U D.1 (capacity H A B) (D.2 t)).image
    (fun v => (tag t,v))

theorem anchors_mem (D : Design G k) (tag : Tag k ↪ T) (x : Numeric T H A B) :
    x ∈ anchors p P R U D tag ↔
      ∃ t, tag t = x.1 ∧ x.2 ∈ admitted p P R U D.1 (capacity H A B) (D.2 t) := by
  rcases x with ⟨l,v⟩
  rw [anchors,mem_biUnion]
  constructor
  · rintro ⟨t,_,hx⟩
    obtain ⟨v',hv',he⟩ := mem_image.mp hx
    obtain ⟨h1,rfl⟩ := Prod.mk.inj he
    exact ⟨t,h1,hv'⟩
  · rintro ⟨t,ht,hv⟩
    exact ⟨t,mem_univ _,mem_image.mpr ⟨v,hv,Prod.ext ht rfl⟩⟩

theorem anchors_card (D : Design G k) (tag : Tag k ↪ T) :
    (anchors p P R U D tag).card =
    ∑ t : Tag k, (admitted p P R U D.1 (capacity H A B) (D.2 t)).card := by
  unfold anchors
  rw [card_biUnion]
  · exact sum_congr rfl fun t _ => card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2)
  · intro a _ b _ hab
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    obtain ⟨y,_,he⟩ := mem_image.mp hv'
    exact hab (tag.injective (Prod.mk.inj he.symm).1)

theorem anchors_lower (D : Design G k) (hd : GoodDesign D) (tag : Tag k ↪ T)
    (hk : 512 ≤ k) (hN : Fintype.card G = 192632*k)
    (h : (𝔼 t : Tag k, (loss p P R false (D.2 t) + loss p P U true (D.2 t))) ≤ 6) :
    2 ^ (809856*k) ≤ 2560000 * (anchors p P R U D tag).card := by
  let f (t : Tag k) := loss p P R false (D.2 t) + loss p P U true (D.2 t)
  let Q := univ.filter (fun t => f t ≤ 200)
  let V (t : Tag k) := admitted p P R U D.1 (capacity H A B) (D.2 t)
  have hq : Fintype.card (Tag k) ≤ 2 * Q.card :=
    half_good f (fun t => add_nonneg (loss_nonneg _ _ _ _ _) (loss_nonneg _ _ _ _ _)) h
  have hC : Q.card * Fintype.card (Word G) ≤
      1280000 * (anchors p P R U D tag).card := by
    rw [anchors_card,← smul_eq_mul,← sum_const,mul_sum]
    refine (sum_le_sum (s:=Q) (fun t ht =>
      admitted_lower p P R U D hd hk hN (D.2 t) (mem_filter.mp ht).2)).trans ?_
    exact sum_le_sum_of_subset (subset_univ _)
  have he : 2 ^ (809856*k) = Fintype.card (Tag k)*Fintype.card (Word G) := by
    rw [binary_card,word_card,hN,←pow_add,show 809856*k=39328*k+4*(192632*k) by ring]
  rw [he]
  exact (Nat.mul_le_mul_right _ hq).trans (by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 hC).trans_eq (by ring))

end Word3.Orbit
