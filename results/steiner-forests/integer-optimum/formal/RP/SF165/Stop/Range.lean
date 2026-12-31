import RP.SF165.Stop.Auction

/-! A space bound for the price loop on *all* public records. There
is no feasibility hypothesis, and it does not use the comparison proof. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F : Finset E} {L B S : Finset V} {x y : V}
    {p q : V → ℚ} {a b σ : ℚ}

namespace Shop
open R65.Stop.Units

variable [Fintype V] [QCode V] [QCode E] {m : Shop V} {w : Lot V E} {k : ℕ}

def levels (m : Shop V) := insert 0 (univ.image m.prize)

def listed (m : Shop V) (w : Lot V E) := w.2.1 ∈ m.levels ∧ w.2.2 ∈ m.levels

omit [DecidableEq V] [QCode V] in
theorem cap_listed (m : Shop V) (S : Finset V) : peak m.prize S ∈ m.levels := by
  have hh : peak m.prize S ∈ insert 0 (S.image m.prize) := max'_mem ..
  exact insert_subset_insert _ (image_mono _ (subset_univ S)) hh

theorem in_list (he : m.select g N k q = some w) : m.listed w := by
  have hw : w ∈ m.choices g N k q := mem_serial.mp
    (List.mem_of_mem_head? (show w ∈ (m.choices g N k q).serial.head? from he))
  obtain ⟨u,_,hw⟩ := mem_biUnion.mp hw
  obtain ⟨r,_,rfl⟩ := mem_image.mp hw
  rw [sell]
  split
  · exact ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)),
      mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))⟩
  exact ⟨cap_listed ..,cap_listed ..⟩

def sized (m : Shop V) (n : ℕ) (r : Register V (Lot V E)) :=
  r.1 ≤ n ∧ r.2.1.length ≤ n ∧
    (∀ w ∈ r.2.1, m.listed w) ∧ ∀ v, r.2.2 v ≤ Units.D+n

theorem iterated (g : Net V E D) (N : Finset E) (k : ℕ) (m : Shop V) (n : ℕ) :
    let A := m.auction g N k
    (A.next^[n]) (Auction.seed V (Lot V E)) = A.run n := by
  intro A
  induction n with
  | zero => exact rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,Auction.run]

theorem sized_run (g : Net V E D) (N : Finset E) (k : ℕ) (m : Shop V) (n : ℕ) :
    m.sized n ((m.auction g N k).run n) := by
  induction n with
  | zero => simp [Auction.run,Auction.seed,sized]
  | succ n ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    rw [Auction.run,Auction.next]
    split
    next hl =>
      cases he : (m.auction g N k).choose
          (Units.quote (m.auction g N k).price ((m.auction g N k).run n).2.2) with
      | none =>
        refine ⟨Nat.succ_le_succ h1,Nat.le_succ_of_le h2,h3,?_⟩
        intro v
        exact (Nat.sub_le ..).trans ((h4 v).trans
          (Nat.add_le_add_left (Nat.le_succ n) _))
      | some w =>
        refine ⟨Nat.le_succ_of_le h1,Nat.succ_le_succ h2,?_,?_⟩
        · intro w' hw
          rcases List.mem_cons.mp hw with rfl|h
          · exact in_list (m:=m) (g:=g) (N:=N) (k:=k) he
          exact h3 _ h
        intro v
        dsimp only [spend]
        have hh := h4 v
        split <;> omega
    exact ⟨Nat.le_succ_of_le h1,Nat.le_succ_of_le h2,h3,
      fun v => (h4 v).trans (Nat.add_le_add_left (Nat.le_succ n) _)⟩

end Shop

end
end R65.Stop
