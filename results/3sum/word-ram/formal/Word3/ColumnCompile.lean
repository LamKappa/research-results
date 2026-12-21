import Word3.ColumnFast
import Word3.ColumnBudget
import Word3.RawFields

/-!
A caller may read a source key from the input or from an already verified
dictionary. The only two grouped weight reads are multiplicity and the
sum of the original signed weights. The unit channel is one per distinct
key; it is deliberately independent of both grouped reads.
-/
set_option autoImplicit false
namespace Word3.Columns
open Word3.Ram Word3.Zero Word3.Zero.Low

variable {X : Type} {C : Context X} {I : X → Instance}
    {d t : X → ℕ} {a : X → ℤ} {κ g K : ℕ}

def entry (d K : ℕ) (t : Fin (schedule (d+1) K).length) : Job (d+1) :=
  (schedule (d+1) K).get t

def pick (κ K n : ℕ) (t : Fin (schedule (Scale.internal κ n+1) K).length) :=
  entry (Scale.internal κ n) K t

theorem fast_left (r : Raw C I κ g) (ha : Fast C a)
    (hs : ∀ x, (a x).natAbs ≤ C.n x ^ κ)
    (hc : Fast C (fun x => Cell.channel (I x).A (a x)))
    (hw : Fast C (fun x => Grouped.mass (I x).A (I x).f (a x)))
    (ht : NatFast C t) (hi : ∀ x, t x < (schedule (Scale.internal κ (C.n x)+1) K).length) :
    Fast C (fun x => left (I x) (Scale.base κ) (C.n x ^ κ)
      (pick κ K (C.n x) ⟨t x,hi x⟩) (a x)) := by
  have hv := shifted_fast ha (r.size.pow κ) hs
  have hweights : ∀ k, Fast C (fun x => weight (I x).A (I x).f k (a x)) := by
    rintro (_|_|_)
    · exact Fast.const C 1
    · exact hc
    · exact hw
  exact item_fast (w := fun x k => weight (I x).A (I x).f k (a x)) (callable_x C)
    (Nat.zero_lt_of_lt (Scale.base_ge κ)) r.internal hv ht hweights hi

theorem fast_right (r : Raw C I κ g) (ha : Fast C a)
    (hs : ∀ x, (a x).natAbs ≤ C.n x ^ κ)
    (hc : Fast C (fun x => Cell.channel (I x).B (a x)))
    (hw : Fast C (fun x => Grouped.mass (I x).B (I x).g (a x)))
    (ht : NatFast C t) (hi : ∀ x, t x < (schedule (Scale.internal κ (C.n x)+1) K).length) :
    Fast C (fun x => right (I x) (Scale.base κ) (C.n x ^ κ)
      (pick κ K (C.n x) ⟨t x,hi x⟩) (a x)) := by
  have hv := shifted_fast ha (r.size.pow κ) hs
  have hweights : ∀ k, Fast C (fun x => weight (I x).B (I x).g k (a x)) := by
    rintro (_|_|_)
    · exact Fast.const C 1
    · exact hc
    · exact hw
  exact item_fast (w := fun x k => weight (I x).B (I x).g k (a x)) (callable_y C)
    (Nat.zero_lt_of_lt (Scale.base_ge κ)) r.internal hv ht hweights hi

theorem queries_fast (hd : NatFast C d) (J : ℕ) : NatFast C (fun x => queries (d x) J) := by
  have h (js : List ℕ) :
      NatFast C (fun x => (js.map fun j => (6*d x)^j).sum) := by
    induction js with
    | nil => exact NatFast.const C 0
    | cons j js ih =>
      exact (((NatFast.const C 6).mul hd).pow j).add ih
  exact h _

theorem requests_fast (hd : NatFast C d) (K : ℕ) :
    NatFast C (fun x => Packet.requestCount (d x) K) :=
  ((queries_fast hd (2*K)).add (queries_fast hd K)).add (queries_fast hd K)

theorem count_fast (hd : NatFast C d) (K : ℕ) :
    NatFast C (fun x => (schedule (d x) K).length) :=
  (requests_fast hd K).change (fun _ => (schedule_length _ _).symm)

theorem end_fast (hd : NatFast C d) (K : ℕ) : NatFast C (fun x => endAt (d x) K) := by
  have r := requests_fast hd K
  have u := (NatFast.const C (4*K+3)).add ((NatFast.const C 2).mul r)
  have v := (NatFast.const C (Packet.window (Emit.head 0 K) K)).add u
  exact (NatFast.const C base).add ((v.add (NatFast.const C 2)).add hd)

theorem layout_fast {N U : X → ℕ} (hd : NatFast C d) (hN : NatFast C N)
    (hU : NatFast C U) (K : ℕ) : NatFast C (fun x => layout (d x) K (N x) (U x)) :=
  (((end_fast hd K).add hN).add ((requests_fast hd K).mul hU)).add ((NatFast.const C 2).mul hU)

end Word3.Columns
