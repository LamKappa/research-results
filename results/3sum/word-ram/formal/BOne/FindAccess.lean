import BOne.FindSeries

/- Adapted from Word3/ResolveAccess.lean in W1 for the B1 integer design. -/

/-! Access arbitrary original source and target positions, with all
    address arithmetic and the three array reads accounted for. -/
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

namespace Reads
variable (r : Reads C V)
private theorem plans (V : X → View T w) :
    ∃ P : (x : X) → Rank.Plan p ((V x).d+1) (V x).h (V x).low,
      ∀ x, (V x).agrees (P x) :=
  ⟨fun x => (V x).plan,fun x => (V x).agreement⟩

include r

theorem left {i : (x : X) → Fin (V x).inst.a} (hi : NatFast C (fun x => (i x).val)) :
    Fields C p (fun x => (V x).h) (fun x => (V x).low)
      (fun x => (V x).tags.left ((V x).inst.A (i x))) := by
  obtain ⟨P,h⟩ := plans V
  have he := r.fields_of P (fun hx => (h _).1 _ (r.ready hx))
    (i:=fun x => Fin.castAdd (V x).inst.c (Fin.castAdd (V x).inst.b (i x))) hi
  exact he.change fun x => (h x).2.1 (i x)

theorem right {i : (x : X) → Fin (V x).inst.b} (hi : NatFast C (fun x => (i x).val)) :
    Fields C p (fun x => (V x).h) (fun x => (V x).low)
      (fun x => (V x).tags.right ((V x).inst.B (i x))) := by
  obtain ⟨P,h⟩ := plans V
  have he := r.fields_of P (fun hx => (h _).1 _ (r.ready hx))
    (i:=fun x => Fin.castAdd (V x).inst.c (Fin.natAdd (V x).inst.a (i x))) (r.raw.left.add hi)
  exact he.change fun x => (h x).2.2.1 (i x)

theorem target {i : (x : X) → Fin (V x).inst.c} (hi : NatFast C (fun x => (i x).val)) :
    Fields C p (fun x => (V x).h) (fun x => (V x).low)
      (fun x => (V x).tags.target ((V x).inst.C (i x))) := by
  obtain ⟨P,h⟩ := plans V
  have he := r.fields_of P (fun hx => (h _).1 _ (r.ready hx))
    (i:=fun x => Fin.natAdd ((V x).inst.a+(V x).inst.b) (i x))
      ((r.raw.left.add r.raw.right).add hi)
  exact he.change fun x => (h x).2.2.2 (i x)

theorem flagA {i : (x : X) → Fin (V x).inst.a} (hi : NatFast C (fun x => (i x).val)) :
    NatFast C (fun x =>
      (Labels.collides (keys (V x).inst.A) (V x).tags.left ((V x).inst.A (i x))).toNat) := by
  apply NatFast.load ((r.first.add ((NatFast.const C 3).mul r.raw.all)).add hi)
  · intro x D m h
    have hs := r.stop h
    refine ⟨?_,((V x).marks (r.ready h)).1 (i x)⟩
    change (V x).start + 3*(V x).N + (i x).val < D.words
    have hv : (i x).val < (V x).N := by unfold View.N Rank.Raw.total;omega
    omega
  exact (Bound.const C.n 1).of_le (fun _ => Bool.toNat_le _)

theorem flagB {i : (x : X) → Fin (V x).inst.b} (hi : NatFast C (fun x => (i x).val)) :
    NatFast C (fun x =>
      (Labels.collides (keys (V x).inst.B) (V x).tags.right ((V x).inst.B (i x))).toNat) := by
  apply NatFast.load ((r.first.add ((NatFast.const C 3).mul r.raw.all)).add (r.raw.left.add hi))
  · intro x D m h
    have hs := r.stop h
    refine ⟨?_,((V x).marks (r.ready h)).2 (i x)⟩
    change (V x).start + 3*(V x).N + ((V x).inst.a+(i x).val) < D.words
    have hv : (V x).inst.a+(i x).val < (V x).N := by unfold View.N Rank.Raw.total;omega
    omega
  exact (Bound.const C.n 1).of_le (fun _ => Bool.toNat_le _)

end Reads
end BOne.Resolve
