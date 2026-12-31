import BOne.FilterDeposits
import BOne.TicketUse
import BOne.FrontComplete

/-! Local populations of a single shift and tag.
The left enumeration is by missing code and real site.
The right enumeration is by observation, then by position. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)

abbrev Tag (p m n : ℕ) := Fin n → Tags p m
abbrev Letter (p m J : ℕ) := GAlphabet p m J × Tags p m
def zip (d : ShiftWord p m J n) (t : Tag p m n) (i : Fin n) := (d i,t i)

abbrev Missing (d : ShiftWord p m J n) (t : Tag p m n) :=
  (i : Fin n) → T.L.Free (d i) (t i)
abbrev Seen (d : ShiftWord p m J n) (t : Tag p m n) :=
  (i : Fin n) → T.L.View (d i) (t i)
abbrev Left (a : Letter p m J) := T.L.Free a.1 a.2 × Site (H p m) (E p m)
abbrev Right (a : Letter p m J) := T.L.View a.1 a.2

theorem nonemptyL (a : Letter p m J) : Nonempty (Left T a) :=
  ⟨(fun _ => false,(0,0))⟩
theorem nonemptyR (a : Letter p m J) : Nonempty (Right T a) :=
  ⟨⟨(fun _ => false,fun _ => false),fun _ _ _ => rfl⟩⟩

variable (d : ShiftWord p m J n) (t : Tag p m n)
abbrev Sheet := Missing T d t × PairSite p m n
abbrev LayoutRow := Mixed.Family (Left T) (zip d t)
def length := Mixed.width (Left T) (zip d t)

def split : LayoutRow T d t ≃ Sheet T d t where
  toFun f := (fun i => (f i).1,(fun i => (f i).2.1,fun i => (f i).2.2))
  invFun x i := (x.1 i,(x.2.1 i,x.2.2 i))
  left_inv _ := rfl
  right_inv _ := rfl

def listing : Fin (length T d t) ≃ Sheet T d t :=
  let _ : ∀ a, Nonempty (Left T a) := nonemptyL T
  (Mixed.vectors (Left T) (zip d t)).trans (split T d t)

theorem length_eq : length T d t = Fintype.card (Missing T d t)*Fintype.card (PairSite p m n) :=
  (Fintype.card_fin _).symm.trans ((Fintype.card_congr (listing T d t)).trans (Fintype.card_prod _ _))

def looks (v : Seen T d t) : Looks T.L d := fun i => ⟨t i,v i⟩

def stitch (a : Missing T d t) (v : Seen T d t) := (T.pane d).join ⟨t,a,v⟩

theorem view_eq (a : Missing T d t) (v : Seen T d t) :
    see T.L d (stitch T d t a v) = looks T d t v := by
  funext i
  let z := v i
  let h := Word3.Orbit.splitEquiv (T.L.mask (t i)) (T.L.next (d i) (t i))
  exact congrArg (Sigma.mk (t i) : T.L.View (d i) (t i) → T.L.Views (d i))
    (congrArg Prod.fst (h.apply_symm_apply (z,a i)))

end BOne.Join
