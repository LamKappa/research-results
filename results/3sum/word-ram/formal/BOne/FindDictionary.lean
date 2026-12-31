import Word3.ResolveArea
import BOne.OldInventoryRead
import Word3.ResolvePacked

/- Adapted from Word3/ResolveDictionary.lean in W1 for the B1 integer design. -/

/-! A fresh first-index dictionary keyed by full packed labels. Its
    values are original positions. Both the source tape and directory
    nodes are counted in the span. -/
set_option autoImplicit false
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Source Trie

def pitch (n : ℕ) := 2*n + 3*(2+n*depth 2 n)
def dict (B n : ℕ) := B + 2*n

theorem span_eq (B n : ℕ) :
    Batch.span (dict B n) n (depth 2 n) = B+pitch n := by
  unfold Batch.span past edge dict pitch
  ring

theorem span_bound {B N n : ℕ} (h : N ≤ n) :
    Batch.span (dict B n) N (depth 2 n) ≤ B+pitch n := by
  rw [←span_eq]
  have := Nat.mul_le_mul_right (depth 2 n) h
  unfold Batch.span past edge
  omega

variable {X : Type} {C : Context X} {N B : X → ℕ}
    {v : (x : X) → Fin (N x) → ℤ}

def Keyed (C : Context X) (B : X → ℕ) {N : X → ℕ} (v : (x : X) → Fin (N x) → ℤ)
    (x : X) (u : Store) :=
  Present (dict (B x) (C.n x)) (depth 2 (C.n x)) (1+N x*depth 2 (C.n x))
    (indexValue C 2 v x) u

theorem keyed_stable (h : Source.Column C 2 v) :
    ArrayRun.Stable B (fun x => B x + pitch (C.n x)) (Keyed C B v) := by
  intro x r y t e
  exact Present.move t (fun i hi he => e _ ((Nat.le_add_right _ _).trans hi)
    (he.trans_le (span_bound (h.short x))))

theorem pitch_fast (hn : NatFast C C.n) : NatFast C (fun x => pitch (C.n x)) :=
  ((NatFast.const _ 2).mul hn).add ((NatFast.const _ 3).mul
    ((NatFast.const _ 2).add (hn.mul (depth_read 2 hn).read)))

theorem dict_fast (hb : NatFast C B) (hn : NatFast C C.n) :
    NatFast C (fun x => dict (B x) (C.n x)) :=
  hb.add ((NatFast.const _ 2).mul hn)

theorem build_index (h : Source.Column C 2 v) (hb : NatFast C B)
    (a : Area C B (fun x => B x+pitch (C.n x))) :
    ArrayRun.Run C N B (fun x => B x+pitch (C.n x)) (Keyed C B v) := by
  have hu (x : X) : B x + 2*N x ≤ B x + pitch (C.n x) := by
    have := h.short x
    unfold pitch;omega
  have hw : Model.Setup C (fun x => dict (B x) (C.n x)) (fun x => depth 2 (C.n x)) B N := by
    refine ⟨a.reserved (fun _ => Nat.le_add_right ..),dict_fast hb h.scale,depth_read 2 h.scale,
      hb,h.count,a.free hu,fun x => (a.low x).1.trans (a.low x).2,?_,?_⟩
    · exact fun x => Nat.add_le_add_left (Nat.mul_le_mul_left _ (h.short x)) _
    exact fun t => (span_bound (h.short _)).trans (a.high t)
  apply (Model.build_table hw h.primary).imp
  intro x D r y hr e
  have frame : ArrayRun.Frame C B (fun x => B x+pitch (C.n x)) x r y := by
    intro i hi he ht
    apply e.same i hi he
    exact ht.imp_right ((span_bound (h.short x)).trans ·)
  exact ⟨a.stable hr frame,frame,e.table⟩

theorem available_index (h : Source.Column C 2 v) (hb : NatFast C B)
    (hlo : ∀ x, C.fence x ≤ B x)
    (hh : ∀ {x D r}, C.ready x D r → B x+pitch (C.n x) ≤ D.words ∧ Keyed C B v x r) :
    Source.First C 2 v (fun x => dict (B x) (C.n x)) :=
  ⟨h,dict_fast hb h.scale,fun t =>
    ⟨(hlo _).trans (Nat.le_add_right ..),(span_bound (h.short _)).trans (hh t).1,(hh t).2⟩⟩

end BOne.Resolve
