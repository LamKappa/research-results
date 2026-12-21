import Word3.ProbeRoute
import Word3.ProbeFold

/-! Actual one-cell debits while streaming over all displacement passes.
The proof evaluates an arbitrary cell of the one resulting buffer. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {α G T H A J I Y : Type} {k d j : ℕ}
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I] [AddCommGroup Y] [DecidableEq Y]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I (ell p d) k) (g : Name p d) (t : I → Tag k)
  (L : Lanes α (Direct p d) (Hi I H A) (Band I T J) Y)
  (τ : Origin d)

open Phys

abbrev Pass (b : Block G T H (A × J) A k) (I : Type) (d : ℕ) :=
  Origin d × (I → Fin b.batches) × (I → Tag k)

abbrev Point (α : Type) (p d : ℕ) (I H A : Type) := α × Direct p d × Hi I H A
abbrev Buffer (α : Type) (p d : ℕ) (I H A : Type) := Point α p d I H A → ℤ

variable [DecidableEq α]
   (r : Codec (Direct p d × Inter I G))
   (l : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) Y))
   (fa fb : α → ℤ)

def debit (B : Buffer α p d I H A) (q : Packet b.design R g t α) : Buffer α p d I H A :=
  let o := out b ids R g t L τ q
  if verify b ids R g t L τ q then
    Function.update B o (B o - fa q.2.1 * fb q.1.2)
  else B

def onePass (s : Pass b I d) (B : Buffer α p d I H A) :=
  stream L (adapter p b s.2.1 R g s.2.2) s.1 g r l
    (debit b s.2.1 R g s.2.2 L s.1 fa fb) B

def tap (s : Pass b I d) (x : Point α p d I H A) :=
  ∑ q ∈ returned b s.2.1 R g s.2.2 L s.1,
    amount b s.2.1 R g s.2.2 L s.1 fa fb x.1 x.2.1 x.2.2 q

def adjust (hj : j ≤ ell p d) (B : Buffer α p d I H A) :=
  (moves hj).toList.foldl (fun buffer g =>
    (univ : Finset (Pass b I d)).toList.foldl (fun acc s =>
      onePass b R g L r l fa fb s acc) buffer) B

def correction (hj : j ≤ ell p d) (x : Point α p d I H A) :=
  ∑ g ∈ moves hj, ∑ s : Pass b I d, tap b R g L fa fb s x

omit [DecidableEq Y] [Fintype T] [DecidableEq I] in
theorem debit_at (B : Buffer α p d I H A) (q : Packet b.design R g t α) (x : Point α p d I H A) :
    debit b ids R g t L τ fa fb B q x = B x +
      -amount b ids R g t L τ fa fb x.1 x.2.1 x.2.2 q := by
  unfold debit amount sent
  by_cases hv : verify b ids R g t L τ q
  · by_cases he : out b ids R g t L τ q = x
    · subst x
      simp [hv,sub_eq_add_neg]
    · simp [hv,he,Ne.symm he,Function.update_of_ne]
  · simp [hv]

omit [Fintype T] in
theorem onePass_at (s : Pass b I d) (B : Buffer α p d I H A) (x : Point α p d I H A) :
    onePass b R g L r l fa fb s B x = B x + -tap b R g L fa fb s x := by
  have h := stream_value L (adapter p b s.2.1 R g s.2.2) s.1 g r l
    (debit b s.2.1 R g s.2.2 L s.1 fa fb) (fun u => u x)
    (fun q => -amount b s.2.1 R g s.2.2 L s.1 fa fb x.1 x.2.1 x.2.2 q)
    (fun u q => debit_at b s.2.1 R g s.2.2 L s.1 fa fb u q x) B
  rw [expand_eq,sum_neg_distrib] at h
  exact h

omit [Fintype T] in
theorem adjust_at (hj : j ≤ ell p d) (B : Buffer α p d I H A) (x : Point α p d I H A) :
    adjust b R L r l fa fb hj B x = B x - correction b R L fa fb hj x := by
  unfold adjust correction
  rw [sub_eq_add_neg,←sum_neg_distrib]
  have he (v : Name p d) (u : Buffer α p d I H A) :
      ((univ : Finset (Pass b I d)).toList.foldl
        (fun acc s => onePass b R v L r l fa fb s acc) u) x =
      u x + -(∑ s, tap b R v L fa fb s x) := by
    have h := fold_accumulate (univ : Finset (Pass b I d)).toList
      (fun acc s => onePass b R v L r l fa fb s acc) (fun u => u x)
      (fun s => -tap b R v L fa fb s x) (fun u s => onePass_at b R v L r l fa fb s u x) u
    rw [←List.sum_toFinset _ (nodup_toList _),toList_toFinset,sum_neg_distrib] at h
    exact h
  have h := fold_accumulate (moves hj).toList
    (fun buffer v => (univ : Finset (Pass b I d)).toList.foldl
      (fun acc s => onePass b R v L r l fa fb s acc) buffer) (fun u => u x)
    (fun v => -(∑ s, tap b R v L fa fb s x)) (fun u v => he v u) B
  rw [←List.sum_toFinset _ (nodup_toList _),toList_toFinset] at h
  exact h

end Word3.Probe
