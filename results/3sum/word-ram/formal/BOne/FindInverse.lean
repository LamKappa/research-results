import BOne.FindTrial

/- Adapted from Word3/ResolveInverse.lean in W1 for the B1 integer design. -/

/-! Read an arbitrary complete label through both inverse dictionaries.
    Complementation is coordinatewise subtraction in the prime field;
    packed words are never subtracted as whole ordinary integers. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {V : X → View T w}

open Witness Accounting

variable {H L : X → ℕ}

theorem Fields.sub {v u : (x : X) → Rank.Dig p (H x) × Rank.Dig p (L x)}
    (h : Fields C p H L v) (g : Fields C p H L u) :
    Fields C p H L (fun x => v x - u x) :=
  ⟨h.high.zip g.high (· - ·),h.low.zip g.low (· - ·)⟩

theorem label_series {i : (x : X) → Fin (p^(H x))} (h : Width C H)
    (hi : NatFast C (fun x => (i x).val)) :
    Series C (N:=H) (fun x => label p (H x) (i x)) := by
  apply Series.of_label h
  exact hi.change (fun x => by rw [label,Equiv.apply_symm_apply])

theorem label_pair {i : (x : X) → Fin (p^(H x))} {u : (x : X) → Fin (p^(L x))}
    (h : Width C H) (l : Width C L)
    (hi : NatFast C (fun x => (i x).val)) (hu : NatFast C (fun x => (u x).val)) :
    Fields C p H L (fun x => (label p (H x) (i x),label p (L x) (u x))) :=
  ⟨label_series (i:=i) h hi,label_series (i:=u) l hu⟩

namespace Ready
variable (s : Ready C V)
variable {u : (x : X) → Rank.Dig p (V x).h × Rank.Dig p (V x).low}
include s

theorem findA (hu : Fields C p (fun x => (V x).h) (fun x => (V x).low) u) :
    Fast C (fun x => pos (findPos (V x).inst.A (V x).tags.left (u x))) := by
  obtain ⟨_,h⟩ := s.dirA
  have t := hu.encode_fast s.data.high s.data.low
  have hw (x : X) : (encode (u x)).natAbs ≤ C.n x ^ 2 := by
    rw [s.data.eq];exact (V x).key_bound _
  exact (Source.read_index h C.self t hw).change fun x =>
    position_eq (V x).inst.A (V x).tags.left (u x)

theorem findB (hu : Fields C p (fun x => (V x).h) (fun x => (V x).low) u) :
    Fast C (fun x => pos (findPos (V x).inst.B (V x).tags.right (u x))) := by
  obtain ⟨_,h⟩ := s.dirB
  have t := hu.encode_fast s.data.high s.data.low
  have hw (x : X) : (encode (u x)).natAbs ≤ C.n x ^ 2 := by
    rw [s.data.eq];exact (V x).key_bound _
  exact (Source.read_index h C.self t hw).change fun x =>
    position_eq (V x).inst.B (V x).tags.right (u x)

end Ready
end BOne.Resolve
