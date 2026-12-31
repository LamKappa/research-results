import BOne.FindRank

/- Adapted from Word3/ResolveFlags.lean in W1 for the B1 integer design. -/

/-! The fourth deployed array marks collisions of distinct values. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

private theorem same_marks {d d' h h' l l' : ℕ} (x : Instance)
    {P : Rank.Plan p d h l} {Q : Rank.Plan p d' h' l'}
    {u : Rank.Data ℤ p d} {v : Rank.Data ℤ p d'}
    (hd : d=d') (hh : h=h') (hl : l=l') (he : HEq P Q) (hv : HEq u v) :
    Labels.collides (keys x.A) (P.full ∘ u.x) =
      Labels.collides (keys x.A) (Rank.tags v Q).left ∧
    Labels.collides (keys x.B) (P.full ∘ u.y) =
      Labels.collides (keys x.B) (Rank.tags v Q).right := by
  subst d' h' l'
  rw [eq_of_heq he,eq_of_heq hv]
  exact ⟨rfl,rfl⟩

namespace View
variable (v : View T w)

def signed := Rank.signedData p v.inst v.b v.off v.q

theorem vSigned : HEq v.J.D v.signed := by
  exact HEq.rfl

theorem tag_eq : v.tags = Rank.tags v.signed v.plan := by
  unfold tags BOne.Seed.tag Rank.selectedTags signed plan
  rfl

theorem mark_core {r : Store} (P : Rank.Plan p (v.d+1) v.h v.low)
    (hr : v.J.Marked (v.castPlan P) (Relocate.view (Setup.ranks v.u) r)) :
    (∀ i : Fin v.inst.a, r (v.start+3*v.N+i.val) =
      ↑(Labels.collides (keys v.inst.A) (Rank.tags v.signed P).left (v.inst.A i)).toNat) ∧
    (∀ i : Fin v.inst.b, r (v.start+3*v.N+(v.inst.a+i.val)) =
      ↑(Labels.collides (keys v.inst.B) (Rank.tags v.signed P).right (v.inst.B i)).toNat) := by
  obtain ⟨hl,hr'⟩ := same_marks v.inst (P:=v.castPlan P) (Q:=P) (u:=v.J.D) (v:=v.signed)
    v.vD (show v.J.h=v.h from rfl) (show v.J.l+v.J.t=v.low from rfl) (v.vP P) v.vSigned
  constructor
  · intro i
    rw [start,Nat.add_assoc (Setup.ranks _),Nat.add_assoc (Setup.ranks _),←hl]
    exact hr.left i
  intro i
  rw [start,Nat.add_assoc (Setup.ranks _),Nat.add_assoc (Setup.ranks _),←hr']
  exact hr.right i

theorem marks {r : Store} (hr : v.available r) :
    (∀ i : Fin v.inst.a, r (v.start+3*v.N+i.val) =
      ↑(Labels.collides (keys v.inst.A) v.tags.left (v.inst.A i)).toNat) ∧
    (∀ i : Fin v.inst.b, r (v.start+3*v.N+(v.inst.a+i.val)) =
      ↑(Labels.collides (keys v.inst.B) v.tags.right (v.inst.B i)).toNat) := by
  rw [v.tag_eq]
  exact v.mark_core v.plan hr.2.1

omit [Fact p.Prime] in
theorem inputs (x : Instance) (b off : ℕ) {d : ℕ} (q : Carry.Pattern d) :
    (∀ i : Fin x.a, Rank.Raw.allVectors p b off x q (Fin.castAdd x.c (Fin.castAdd x.b i)) =
      (Rank.signedData p x b off q).x (x.A i)) ∧
    (∀ i : Fin x.b, Rank.Raw.allVectors p b off x q (Fin.castAdd x.c (Fin.natAdd x.a i)) =
      (Rank.signedData p x b off q).y (x.B i)) ∧
    (∀ i : Fin x.c, Rank.Raw.allVectors p b off x q (Fin.natAdd (x.a+x.b) i) =
      (Rank.signedData p x b off q).z (x.C i)) := by
  simp only [Rank.Raw.allVectors,Fin.append_left,Fin.append_right,Function.comp_apply]
  exact ⟨fun _ => trivial,fun _ => trivial,fun _ => trivial⟩

theorem left_core (P : Rank.Plan p (v.d+1) v.h v.low) (i : Fin v.inst.a) :
    P.full (v.vec (Fin.castAdd v.inst.c (Fin.castAdd v.inst.b i))) = (Rank.tags v.signed P).left (v.inst.A i) := by
  exact congrArg P.full ((inputs (p:=p) v.inst v.b v.off v.q).1 i)

theorem right_core (P : Rank.Plan p (v.d+1) v.h v.low) (i : Fin v.inst.b) :
    P.full (v.vec (Fin.castAdd v.inst.c (Fin.natAdd v.inst.a i))) = (Rank.tags v.signed P).right (v.inst.B i) := by
  exact congrArg P.full ((inputs (p:=p) v.inst v.b v.off v.q).2.1 i)

theorem target_core (P : Rank.Plan p (v.d+1) v.h v.low) (i : Fin v.inst.c) :
    P.full (v.vec (Fin.natAdd (v.inst.a+v.inst.b) i)) = (Rank.tags v.signed P).target (v.inst.C i) := by
  exact congrArg P.full ((inputs (p:=p) v.inst v.b v.off v.q).2.2 i)

theorem left (i : Fin v.inst.a) :
    v.plan.full (v.vec (Fin.castAdd v.inst.c (Fin.castAdd v.inst.b i))) = v.tags.left (v.inst.A i) := by
  rw [v.tag_eq]
  exact v.left_core v.plan i

theorem right (i : Fin v.inst.b) :
    v.plan.full (v.vec (Fin.castAdd v.inst.c (Fin.natAdd v.inst.a i))) = v.tags.right (v.inst.B i) := by
  rw [v.tag_eq]
  exact v.right_core v.plan i

theorem target (i : Fin v.inst.c) :
    v.plan.full (v.vec (Fin.natAdd (v.inst.a+v.inst.b) i)) = v.tags.target (v.inst.C i) := by
  rw [v.tag_eq]
  exact v.target_core v.plan i

end View
end BOne.Resolve
