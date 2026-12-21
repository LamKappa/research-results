import Word3.ShiftState

/-! The lookup on the unwritten side is a constant-return branch. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Schedule
open Ram Orbit Orbit.Shifts
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {k : ℕ}
    {M N baseAt : X → ℕ} {R : (x : X) → Rows (Fin (M x)) (N x) k}
variable {G : Type} [Fintype G] (D : Design G k) {s : X → ℕ}

def Partial {m n : ℕ} (b i : ℕ) (t : Store) : Prop :=
  ∀ j : Fin (m*n), i ≤ j.val → t (b+j.val) = payload D m n j

theorem partial_access (hn : NatFast C N) (hs : NatFast C s) (hb : NatFast C baseAt)
    (hsafe : ∀ x, s x ≤ M x * N x)
    (input : ∀ {x dev t}, C.ready x dev t → s x ≤ M x * N x ∧
      baseAt x + M x * N x ≤ dev.words ∧
      Partial D (m:=M x) (n:=N x) (baseAt x) (s x) t) :
    Access C (M:=M) (N:=N) (fun x => scan D (M x) (N x) (s x)) := by
  constructor
  intro Y E π emb i hi j hj
  let rank := fun y => address (i y) (j y)
  let pos := fun y => (rank y).val
  have hp : NatFast E pos :=
    ((hi.mul (emb.nat hn)).add hj).change (fun y => (address_eq _ _).symm)
  let val := fun y => encode (scan D (M (π y)) (N (π y)) (s (π y)) (i y) (j y))
  apply Ram.Static.decode _ (code_inj _)
  have hv : Bound E.n val := (Bound.const _ (Fintype.card (Shift k))).of_le fun _ => code_le _
  let P := fun y => pos y < s (π y)
  apply NatFast.cases (u:=val) (P:=P) (hp.lt (emb.nat hs))
  · let A := E.under P
    have z : NatFast A (fun _ => encode (0:Shift k)) := NatFast.const _ _
    apply NatFast.change z
    intro y
    unfold val
    rw [after D _ _ y.2 (hsafe (π y.val))]
  · let Q := fun y => ¬P y
    have enter := E.enter Q
    apply NatFast.load (enter.nat ((emb.nat hb).add hp))
    · intro y dev m r
      obtain ⟨_,room,actual⟩ := input (emb.ready r)
      have h := Nat.le_of_not_gt y.2
      have t := actual (rank y.val) h
      have e : scan D (M (π y.val)) (N (π y.val)) (s (π y.val)) (i y.val) (j y.val) =
          scan D (M (π y.val)) (N (π y.val)) 0 (i y.val) (j y.val) :=
        before D _ _ h
      refine ⟨(Nat.add_lt_add_left (rank y.val).isLt _).trans_le room,?_⟩
      unfold val
      rw [e]
      exact t.trans (direct_payload D _ _)
    · exact enter.bound hv

end Word3.Schedule
