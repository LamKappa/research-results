import BOne.SiteCode
import BOne.ApplyUpdate
import BOne.DigitCode

/-! Packed representation of all primary records at a site. During
the first two projection stages the colour alphabet has cardinality
one. The same instruction tree then adds signed weights directly. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8192
namespace BOne.Window
open Word3 Word3.Ram Pockets
variable {κ p m k w U cut : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}

namespace Side
variable (s : Side) (r : Page T w U)

def packet : Packet (s.count r) where
  P := p^r.c
  W := (r.n+2)^U
  ink := s.shade r
  coeff i := s.massAt r (s.row r i)
  positive := Nat.pow_pos hp.out.pos
  shade := s.shade_bound r
  bound := s.weight_bound r

def contents (i u : ℕ) := (s.packet r).word (group (s.code r) i u)
def buffer (i : Fin r.bins) := s.contents r 0 i.val

theorem pocket_cap (i u : ℕ) (he : (s.packet r).P ≠ 1) :
    (group (s.code r) i u).length ≤ p^Size.order := by
  have h : r.c ≠ 0 := fun v => he (by simp only [packet,v,pow_zero])
  exact (capacity (s.code r) i u).trans (s.count_cap r h u)

theorem magnitude (i u : ℕ) :
    (s.contents r i u).natAbs ≤
      s.count r*(r.n+2)^U+(base (p^r.c) ((r.n+2)^U))^(p^Size.order) :=
  (s.packet r).cap (shorter _ _ _) (s.pocket_cap r i u)

theorem empty (a : ℕ) : s.contents r (s.count r) a = 0 := by
  simp [contents,Pockets.zero,Packet.word,Pockets.encode]

theorem push (i : Fin (s.count r)) :
    s.contents r i.val (s.code r i) = (s.packet r).payload i +
      (s.packet r).factor * s.contents r (i.val+1) (s.code r i) := by
  rw [contents,Pockets.next,ite_eq_left rfl,Packet.word_cons];rfl

theorem skip (i : Fin (s.count r)) (a : ℕ) (h : a ≠ s.code r i) :
    s.contents r i.val a = s.contents r (i.val+1) a := by
  rw [contents,Pockets.next,ite_eq_right h.symm];rfl

def locate (i : Fin (s.count r)) : Fin r.bins := ⟨s.code r i,s.code_bound r i⟩

variable {X : Type} {E : Context X} {π : X → Board T w U cut}

def column (π : X → Board T w U cut) :
    Update.Schedule (fun x => s.count (π x).r) (fun x => (π x).r.bins) where
  atSlot x := s.locate (π x).r
  row x v j := s.contents (π x).r v j.val
  other x i j h := s.skip (π x).r i j.val fun e => h (Fin.ext e)

variable (e : Embeds E (Board.ctx T w U cut) π)
include e
theorem resources :
    NatFast E (fun x => p^(π x).r.c) ∧ NatFast E (fun x => ((π x).r.n+2)^U) :=
  ⟨((Board.sizes (T:=T) (w:=w) (cut:=cut) (U:=U)).2.2.pull e).capacity p,
    ((e.nat Board.length).add (NatFast.const E 2)).pow U⟩

theorem factor_fast :
    Ram.Fast E (fun x => (s.packet (π x).r).factor) := by
  obtain ⟨a,b⟩ := resources e
  exact Ram.Fast.ite (a.eq (NatFast.const E 1)) (Ram.Fast.const E 1) (base_code a b)

theorem payload_fast {i : (x : X) → Fin (s.count (π x).r)}
    (hi : NatFast E (fun x => (i x).val)) :
    Ram.Fast E (fun x => (s.packet (π x).r).payload (i x)) := by
  obtain ⟨a,b⟩ := resources e
  have w := s.weight e hi
  exact Ram.Fast.ite (a.eq (NatFast.const E 1)) w (item_code b (s.shade_fast e hi) w)

theorem previous (i u : X → ℕ) :
    Bound E.n (fun x => (s.contents (π x).r (i x) (u x)).natAbs) := by
  obtain ⟨a,b⟩ := resources e
  have v := (e.nat s.length_fast).word.mul b.word
  have v' := (base_code a b).word.pow (p^Size.order)
  exact (v.add v').of_le fun x => s.magnitude _ _ _
end Side
end BOne.Window
