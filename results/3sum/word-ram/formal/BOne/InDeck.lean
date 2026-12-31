import BOne.InitialSlots
import Word3.Stamp

/- Adapted from Word3/Deck.lean in the W1 proof. Fixed B1 layout and dimensions. -/

/-! Eight control fields are refreshed for each carry. The three
previously constructed lengths, and compact lists are preserved. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace BOne.Setup
open Word3
open Ram Source Trie Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Rig κ p m k}
open Carry
variable {Y : Type} {E : Context Y} {π : Y → Data T w}
    {q : (y : Y) → Pattern ((π y).dim)}

structure Round (E : Context Y) (π : Y → Data T w)
    (q : (y : Y) → Pattern ((π y).dim)) : Prop where
  reads : Embeds E (live T w) π
  code : NatFast E (fun y => Rank.Raw.bits (q y))
  free : ∀ {y D s u}, E.ready y D s → (∀ i, ¬gap (π y) i → u i = s i) → E.ready y D u

def regAt (π : Y → Data T w) (i : ℕ) (f : Y → ℕ) :=
  Stamp.atNat (fun y => totals i (π y)) f

def headerWords (π : Y → Data T w)
    (q : (y : Y) → Pattern ((π y).dim)) :=
  [regAt π 3 (fun y => Rank.Raw.bits (q y)),
   regAt π 4 (fun y => BOne.Size.high m (π y).copies),
   regAt π 5 (fun y => BOne.Size.middle m (π y).copies),
   regAt π 6 (fun y => BOne.Size.rest m (π y).copies),
   regAt π 7 (fun y => (π y).bits),
   regAt π 13 (fun y => matrix BOne.Size.order (π y).n (π y).inst),
   regAt π 14 (fun y => (π y).cells),
   regAt π 19 (fun y => (π y).copies)]

theorem Round.put (h : Round E π q) {i : ℕ} {f : Y → ℕ}
    (lo : 3 ≤ i) (hi : i ≤ 19) (hf : NatFast E f) :
    Stamp.Legal E (regAt π i f) := by
  have e := (back T w).chain h.reads
  have a := (e.nat (ranks_read T w)).add (NatFast.const E (header BOne.Size.order+i))
  have key (y) : gap (π y) (totals i (π y)) :=
    ⟨Nat.add_le_add_left (Nat.add_le_add_left lo _) _,header_high _ _ hi⟩
  refine ⟨a,hf,?_,?_,?_⟩
  · intro y D s r
    have hz := available ((dictionaries T w).ready (h.reads.ready r))
    exact (key y).2.trans_le ((seq_at _ (by decide : 0 ≤ 3)).trans hz)
  · intro y D s _
    have e₀ : E.fence y = front (π y) := h.reads.fence _
    exact .inr (e₀.le.trans ((bank_low _ 7).trans ((bank_le _).trans (header_low _ i))))
  · intro y D s r
    apply h.free r
    exact fun j hj => set_ne _ _ (fun e => hj (e.symm ▸ key y))

theorem Round.blocks (h : Round E π q) :
    Width E (fun y => (π y).copies) :=
  (Physical.Source.repetitions Data.physical (raw T w).size T.stride).pull ((back T w).chain h.reads)

theorem Round.widths (h : Round E π q) : Stamp.Ready E (headerWords π q) := by
  intro a ha
  have e := (back T w).chain h.reads
  have r := h.blocks
  simp only [headerWords,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.put (i:=3) (by decide) (by decide) h.code
  · exact h.put (i:=4) (by decide) (by decide) (r.left (Seven.highBits*m)).read
  · exact h.put (i:=5) (by decide) (by decide) (r.left (Seven.siteBits*m)).read
  · exact h.put (i:=6) (by decide) (by decide) (r.left (Seven.siteBits*m)).read
  · exact h.put (i:=7) (by decide) (by decide) (NatFast.const E 0)
  · exact h.put (i:=13) (by decide) (by decide) (e.nat ((raw T w).offset BOne.Size.order))
  · exact h.put (i:=14) (by decide) (by decide) (NatFast.const E 0)
  · exact h.put (i:=19) (by decide) (by decide) r.read

end BOne.Setup
