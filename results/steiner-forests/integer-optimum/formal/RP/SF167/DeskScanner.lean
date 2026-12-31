import RP.SF167.DeskScale
namespace R67.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [QCode V] [QCode E] [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E}

variable {t₀ : Table g N p L} {m₀ u₀ : V → V → ℚ} {f₀ : V → V → Claim V E}
  {w₀ : List (V × V)} {τ : List V}

variable {j : V → ℕ} {d₀ d₁ : Printed V E}


abbrev Test (V : Type) := V × Fin shifts
def area (p : V → ℚ) (i : Test V) :=
  let W := under p i.1
  keep W (labels p W.card W) i.2.val

def trial (g : Net V E D) (N : Finset E) (p : V → ℚ) (k : ℕ) (i : Test V) :=
  let W := area p i
  print g N p k W.card W

def answers (g : Net V E D) (N : Finset E) (p : V → ℚ) (k : ℕ) :=
  univ.biUnion fun i : Test V => (trial g N p k i).quotes

omit [QCode V] in
theorem under_label (p : V → ℚ) (v : V) :
    let S := under p v
    let j := labels p S.card S
    Scale p S j ∧ ∀ u ∈ S, j u < S.card := by
  have h := labels_ok (S:=under p v) (p:=p) (fun _ h => (mem_filter.mp h).2.1) le_rfl
  exact ⟨h.1,h.2.1⟩

theorem trial_ok (g : Net V E D) (N : Finset E) (hp : ∀ v, 0 ≤ p v)
    (h0 : Enough shifts k) (i : Test V) :
    Done g N p k (area p i) (trial g N p k i) := by
  have h := (under_label p i.1).1
  have he : area p i ⊆ under p i.1 := filter_subset _ _
  exact print_spec g N hp h0 (h.sub he) i.2.isLt (fun _ h => (mem_filter.mp h).2) le_rfl

theorem count (g : Net V E D) (N : Finset E) (hp : ∀ v, 0 ≤ p v) (h0 : Enough shifts k) :
    (answers g N p k).card ≤ Fintype.card V * shifts * capCount V := by
  have h : (univ : Finset (Test V)).card = Fintype.card V * shifts := by
    simp [Test,Fintype.card_prod]
  rw [← h]
  exact card_biUnion_le_card_mul _ _ _ (fun i _ => (trial_ok g N hp h0 i).honest.small)

theorem supported (hp : ∀ v, 0 ≤ p v) (h0 : Enough shifts k)
    (hb : (F,S) ∈ answers g N p k) :
    ∃ i, (F,S) ∈ (trial g N p k i).quotes ∧ g.Gain N p F S := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
  exact ⟨i,hi,(trial_ok g N hp h0 i).honest.backed _ _ hi⟩

theorem no_bids (hp : ∀ v, 0 ≤ p v) (h0 : Enough shifts k)
    (he : answers g N p k = ∅) : Covered g N p k := by
  intro v
  obtain ⟨h1,h2⟩ := under_label p v
  refine ⟨_,h1,h2,?_⟩
  intro m hm
  let i : Test V := (v,⟨m,hm⟩)
  have h3 : (trial g N p k i).quotes = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e hh
    have hh' : e ∈ answers g N p k := mem_biUnion.mpr ⟨i,mem_univ _,hh⟩
    rw [he] at hh'
    exact notMem_empty _ hh'
  obtain ⟨n,hn,d,_,hist,hc⟩ := (trial_ok g N hp h0 i).certified h3
  exact ⟨n,hn,d,hist,hc⟩

def reader (g : Net V E D) (N : Finset E) (k : ℕ) (p : V → ℚ) :=
  (answers g N p k).serial.head?

theorem blank (hp : ∀ v, 0 ≤ p v) (h0 : Enough shifts k)
    (he : reader g N k p = none) : Covered g N p k :=
  no_bids hp h0 (by simpa using List.head?_eq_none_iff.mp he)

def scanner (g : Net V E D) (N : Finset E) (h0 : Enough shifts k) : g.Scanner N where
  run := reader g N k
  valid p hp := by
    cases he : reader g N k p with
    | none => exact (blank hp h0 he).all hp
    | some a =>
      obtain ⟨F,S⟩ := a
      have hh : (F,S) ∈ answers g N p k :=
        mem_serial.mp (List.mem_of_mem_head? (by rw [show (answers g N p k).serial.head? = _ from he];simp))
      exact (supported hp h0 hh).choose_spec.2

theorem verified (g : Net V E D) (N : Finset E) (h0 : Enough shifts k) :
    Verified g N k (scanner g N h0) := fun _ hp => blank hp h0
end Desk
end
end R67.Net.Band
