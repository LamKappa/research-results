import Word3.LinkFree

/-! A real scan of a finite list and its Cartesian extension. The
primary index is the quotient and the subcube ordinals are successive
remainders. Equal projected labels never identify the primary indices. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}

variable {α β : Type} {s : Finset α} {x : ℕ → α} {y : ℕ → β}

def Indexes (s : Finset α) (x : ℕ → α) :=
  ((List.range s.card).map x).Perm s.toList

theorem index_of_inj (mem : ∀ i < s.card, x i ∈ s)
    (inj : ∀ i < s.card, ∀ j < s.card, x i=x j → i=j) :
    Indexes s x := by
  have nd : ((List.range s.card).map x).Nodup :=
    (List.nodup_range).map_on (fun i hi j hj e =>
      inj i (List.mem_range.mp hi) j (List.mem_range.mp hj) e)
  have sub : ((List.range s.card).map x).toFinset ⊆ s := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact mem i (List.mem_range.mp hi)
  have eq := eq_of_subset_of_card_le sub (by
    rw [List.toFinset_card_of_nodup nd,List.length_map,List.length_range])
  apply (List.perm_ext_iff_of_nodup nd (nodup_toList _)).mpr
  intro a
  rw [←List.mem_toFinset,eq,mem_toList]

theorem Indexes.member (h : Indexes s x) {i : ℕ} (hi : i<s.card) : x i∈s := by
  rw [←mem_toList,←h.mem_iff]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem Indexes.inj (h : Indexes s x) {i j : ℕ} (hi : i<s.card) (hj : j<s.card)
    (e : x i=x j) : i=j :=
  List.inj_on_of_nodup_map (h.nodup_iff.mpr (nodup_toList _))
    (List.mem_range.mpr hi) (List.mem_range.mpr hj) e

variable [Fintype β]

def splitRow (x : ℕ → α) (y : ℕ → β) (i : ℕ) : α × β :=
  (x (i / Fintype.card β),y (i % Fintype.card β))

theorem Indexes.product (h : Indexes s x)
    (g : ∀ {i j}, i<Fintype.card β → j<Fintype.card β → y i=y j → i=j) :
    Indexes (s ×ˢ univ) (splitRow x y) := by
  have part (i : ℕ) (hi : i < (s ×ˢ (univ : Finset β)).card) :
      i / Fintype.card β < s.card ∧ i % Fintype.card β < Fintype.card β := by
    rw [card_product,card_univ] at hi
    have hv := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
    exact ⟨(Nat.div_lt_iff_lt_mul hv).mpr hi,Nat.mod_lt _ hv⟩
  apply index_of_inj
  · intro i hi
    exact mem_product.mpr ⟨h.member (part i hi).1,mem_univ _⟩
  · intro i hi j hj e
    have eq := h.inj (part i hi).1 (part j hj).1 (congrArg Prod.fst e)
    have er := g (part i hi).2 (part j hj).2 (congrArg Prod.snd e)
    calc
      _ = i % Fintype.card β + Fintype.card β * (i / Fintype.card β) := (Nat.mod_add_div _ _).symm
      _ = j := by rw [eq,er,Nat.mod_add_div]

section
variable {r l : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (D : Design G k) (R : Shifts.Rows (Fin r) l k) (g : Binary l) (t : Fin r → Tag k)

def suffixAt (i : ℕ) := splitRow (toggleAt g) (unpackFree D R g t) i
def ticketAt (x : ℕ → α) (i : ℕ) : Ticket α (FreeStrings D R g t) g :=
  splitRow x (suffixAt D R g t) i

def requestAt (x : ℕ → α) (i : ℕ) : Request α g := splitRow x (staticAt g) i

theorem suffix_order : Indexes univ (suffixAt D R g t) := by
  have h : Indexes univ (toggleAt g) :=
    index_of_inj (fun _ _ => mem_univ _) (fun _ hi _ hj e =>
      toggleAt_inj g (by simpa using hi) (by simpa using hj) e)
  have q := h.product (y:=unpackFree D R g t) (fun hi hj e => free_inj D R g t hi hj e)
  rw [univ_product_univ] at q
  exact q

theorem ticket_order (h : Indexes s x) :
    Indexes (s ×ˢ univ) (ticketAt D R g t x) :=
  h.product (fun hi hj e => (suffix_order D R g t).inj
    (by rw [card_univ];exact hi) (by rw [card_univ];exact hj) e)

theorem request_order (h : Indexes s x) : Indexes (s ×ˢ univ) (requestAt g x) :=
  h.product (fun hi hj e => staticAt_inj g hi hj e)

end
end Word3.Probe.Link
