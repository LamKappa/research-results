import RP.Ticket.Matrix
namespace Tickets
open Finset R67
variable {I D : Type} [DecidableEq I] [QCode I] [Fintype D] [DecidableEq D] [QCode D]
  {A S : Finset I} {r : I → Mask D} {B : I → Finset (Mask D)} {k m : ℕ} {i : I}

def replicas (A : Finset I) (B : I → Finset (Mask D)) :=
  A.biUnion fun i => (B i).image (fun w => (i,w))

omit [QCode I] [DecidableEq D] [QCode D] in
@[simp] theorem rep_mem {z : I × Mask D} :
    z ∈ replicas A B ↔ z.1 ∈ A ∧ z.2 ∈ B z.1 := by
  rcases z with ⟨i,w⟩
  simp [replicas]

structure Expansion (A : Finset I) (r : I → Mask D) (B : I → Finset (Mask D)) (m : ℕ) :
    Prop where
  length : ∀ i ∈ A, (B i).card ≤ m
  main : ∀ i ∈ A, r i ∈ B i
  back : ∀ i ∈ A, ∀ w ∈ B i, ∀ j,w j ≠ 0 → r i j ≠ 0

omit [QCode I] [DecidableEq D] [QCode D] in
theorem rep_size (h : Expansion A r B m) : (replicas A B).card ≤ A.card*m :=
  card_biUnion_le_card_mul _ _ _ fun _ hi => card_image_le.trans (h.length _ hi)

omit [QCode I] [DecidableEq D] [QCode D] in
theorem rep_order (h : Expansion A r B m) (hf : small A r k) :
    small (replicas A B) Prod.snd (k*m) := by
  intro j
  have hc : col (replicas A B) Prod.snd j ⊆ replicas (col A r j) B := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    obtain ⟨hi,hw⟩ := rep_mem.mp h1
    exact rep_mem.mpr ⟨mem_filter.mpr ⟨hi,h.back _ hi _ hw _ h2⟩,hw⟩
  exact (card_le_card hc).trans ((card_biUnion_le_card_mul _ _ m
    (fun i hi => card_image_le.trans (h.length i (mem_filter.mp hi).1))).trans
    (Nat.mul_le_mul_right _ (hf j)))

abbrev Page (I D : Type) := Selection (I × Mask D)

def filled (A : Finset I) (B : I → Finset (Mask D)) (t : Page I D) :=
  A.filter fun i => ∀ w ∈ B i,(i,w) ∈ t.kept

def tags (A : Finset I) (B : I → Finset (Mask D)) (t : Page I D) (i : I) :=
  (B i).biUnion fun w => named (replicas A B) Prod.snd t (i,w)

variable {z : Page I D}
omit [QCode I] [QCode D] in
theorem held_rep {w : Mask D} (hi : i ∈ filled A B z) (hw : w ∈ B i) :
    (i,w) ∈ z.kept := (mem_filter.mp hi).2 _ hw

omit [QCode I] in
theorem tags_order (h : Expansion A r B m)
    (hz : Useful (replicas A B) (fields (replicas A B) Prod.snd) z k)
    (hi : i ∈ filled A B z) :
    (tags A B z i).card ≤ m*k ∧ ∀ j ∈ tags A B z i, r i j ≠ 0 := by
  have hm := (mem_filter.mp hi).1
  refine ⟨(card_biUnion_le_card_mul _ _ k (fun w hw =>
    request_bound (f:=col (replicas A B) Prod.snd) (Y:=univ)
      hz (held_rep hi hw))).trans (Nat.mul_le_mul_right _ (h.length _ hm)),?_⟩
  intro j hj
  obtain ⟨w,hw,hy⟩ := mem_biUnion.mp hj
  have hh := request_member (f:=col (replicas A B) Prod.snd) (Y:=univ)
    hz (held_rep hi hw) hy
  exact h.back _ hm _ hw _ (mem_filter.mp hh.2).2

omit [QCode I] in
theorem together (hz : Useful (replicas A B) (fields (replicas A B) Prod.snd) z k)
    (hs : S ⊆ filled A B z) :
    R67.Port.Resolves (S.biUnion (tags A B z)) (S.biUnion B) := by
  have hsub : replicas S B ⊆ z.kept := by
    rintro ⟨i,w⟩ h
    have he := rep_mem.mp h
    exact held_rep (hs he.1) he.2
  have h1 : (replicas S B).image Prod.snd = S.biUnion B := by
    ext w
    simp [Prod.exists]
  have h2 : (replicas S B).biUnion (named (replicas A B) Prod.snd z) =
      S.biUnion (tags A B z) := by
    ext j
    simp [tags,Prod.exists,and_assoc]
  rw [← h1,← h2]
  exact coupled hz hsub

end Tickets
