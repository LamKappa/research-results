import BOne.FindExport

/- Adapted from Word3/ResolveLast.lean in W1 for the B1 integer design. -/

/-! Minimal terminal interface. Registers 0–16, projection labels,
temporary columns, and deletion dictionaries may have arbitrary values.
The terminal driver needs only the tape, the base pointer, the archived
four-word blocks, and room for its result and six padding words. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

structure Last (u : BOne.Setup.Data T w) (R : ℕ) (D : Device) (r : Store) : Prop where
  ports : Setup.Ports u D r
  low : Setup.front u ≤ R
  high : need u R ≤ D.words
  stored : History u R r

variable {R : BOne.Setup.Data T w → ℕ}

def terminal (R : BOne.Setup.Data T w → ℕ) : Context (BOne.Setup.Data T w) where
  n := BOne.Setup.Data.n
  first := 18
  fence := Setup.front
  ready x := Last x (R x)
  stable := fun h e =>
    ⟨(Setup.source T w).stable h.ports e,h.low,h.high,
      history_move h.stored (fun _ hi _ => e _ (.inr (h.low.trans hi)))⟩

theorem last_source : Embeds (terminal R) (Setup.source T w) id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.ports⟩

theorem last_bounds {u : BOne.Setup.Data T w} {B : ℕ} {D : Device} {r : Store}
    (h : Last u B D r) :
    18 ≤ B ∧ B ≤ dest u B ∧ dest u B + 4*u.inst.c + 6 ≤ D.words :=
  ⟨(Setup.front_le u).trans h.low,Nat.le_add_right ..,h.high⟩

theorem last_free : Fill.Free (terminal R) (fun u => dest u (R u)) (fun u => 4*u.inst.c) := by
  constructor
  · intro u D m h
    obtain ⟨_,l,r⟩ := last_bounds h
    exact ⟨h.low.trans l,(Nat.le_add_right ..).trans r⟩
  intro u D r y h e
  obtain ⟨lo,l,_⟩ := last_bounds h
  have hw : 17 < dest u (R u) := lo.trans l
  refine ⟨⟨h.ports.tape,h.ports.length,h.ports.space,
    (e 17 (.inl hw)).trans h.ports.arg⟩,h.low,h.high,?_⟩
  exact history_move h.stored (fun _ _ hi => e _ (.inl hi))

theorem ledger (base : NatFast (Setup.source T w) R) : Ledger (terminal R) id R := by
  refine ⟨last_source,(last_source (R:=R)).nat base,?_,fun h => h.stored⟩
  intro u D r h
  have high := (last_bounds h).2.2
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans high)

theorem finish (base : NatFast (Setup.source T w) R) :
    Does (terminal R) finalTicks (fun u _ _ y => u.inst.Answers y) :=
  (ledger base).export_all last_free
    (fun h => ⟨(show 6 ≤ 18 by decide).trans (last_bounds h).1,h.high⟩)

end BOne.Resolve
