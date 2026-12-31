import BOne.FindDeleted

/- Adapted from Word3/ResolveOption.lean in W1 for the B1 integer design. -/

/-! A one-based code with zero reserved for absence. The RAM proof
    decodes the actual integer before any indexed source read. -/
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

def pos {n : ℕ} (o : Option (Fin n)) : ℤ :=
  match o with
  | none => 0
  | some i => (i.val:ℤ)+1

theorem pos_test {n : ℕ} (o : Option (Fin n)) : 0 < pos o ↔ o.isSome = true := by
  cases o <;> simp [pos]

theorem pos_get {n : ℕ} (o : Option (Fin n)) (h : o.isSome = true) :
    pos o - 1 = ((o.get h).val:ℤ) := by
  cases o with
  | none => cases h
  | some i => simp [pos]

theorem missing {n : ℕ} (o : Option (Fin n)) (h : ¬ o.isSome = true) : o = none := by
  cases o <;> simp_all

theorem optional {N : X → ℕ} {o : (x : X) → Option (Fin (N x))} {f : X → Summary}
    (h : Fast C (fun x => pos (o x))) (none : ∀ x, o x = Option.none → f x = blank)
    (some : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
      ∀ i : (y : Y) → Fin (N (π y)), NatFast E (fun y => (i y).val) →
        (∀ y, o (π y) = Option.some (i y)) → Quick E (fun y => f (π y))) :
    Quick C f := by
  let P := fun x => (o x).isSome = true
  have ht : Tests C P := Tests.change (P:=fun x => 0 < pos (o x))
    ((Fast.const _ 0).lt h) (fun x => pos_test (o x))
  apply Quick.under ht
  · let i := fun y : {x // P x} => (o y.val).get y.2
    have hi : NatFast (C.under P) (fun y => (i y).val) :=
      (((C.enter P).value h).sub (Fast.const _ 1)).change fun y => pos_get _ y.2
    exact some (C.enter P) i hi (fun _ => (Option.some_get _).symm)
  exact (Quick.blank _).change fun x => (none _ (missing _ x.2)).symm

def award (x : Instance) (o : Option Pair) :=
  (o.map (record x)).getD blank

theorem award_hit (x : Instance) (o : Option Pair) :
    (award x o).hit = o.map (Select.getRef x) := by
  cases o <;> rfl

def findPos {h l n : ℕ} (v : Fin n → ℤ) (f : ℤ → Rank.Dig p h × Rank.Dig p l)
    (u : Rank.Dig p h × Rank.Dig p l) :=
  representative (fun i => encode (f (v i))) (encode u)

theorem dir_eq {h l n : ℕ} (v : Fin n → ℤ) (f : ℤ → Rank.Dig p h × Rank.Dig p l)
    (u : Rank.Dig p h × Rank.Dig p l) :
    Labels.dir v f u = (findPos v f u).map v := by
  unfold Labels.dir findPos representative
  rw [List.find?_map]
  have he : ((fun a => f a == u) ∘ v) =
      (fun i => encode (f (v i)) == encode u) := by
    funext i
    simp [encode_inj.eq_iff]
  rw [he]

theorem position_eq {n h l : ℕ} (v : Fin n → ℤ)
    (f : ℤ → Rank.Dig p h × Rank.Dig p l) (u : Rank.Dig p h × Rank.Dig p l) :
    Source.position (fun i => encode (f (v i))) (encode u) = pos (findPos v f u) := by
  unfold Source.position findPos pos
  cases representative (fun i => encode (f (v i))) (encode u) <;> rfl

end BOne.Resolve
