import DD.Weave.Distance
import DD.Weave.Send
import DD.Weave.One
/-! Carried parameters at the upper end of a branch. Only two fields
are discretionary: the integer state and the continuous incoming angle.
All statistics used for them belong to the comparison proof. -/
namespace DD.Weave
open Early Price Twig KSum Tile Tile.Kind Budget
noncomputable section

structure Note where
  state : ℕ
  angle : ℝ := 0

def zero : Note := ⟨0,0⟩

variable {V ι : Type}

def immediate : BTree V → Bool
  | .fork _ (.tip _) _ (.fork ..) _ => true
  | _ => false

structure Post (V : Type) where
  source : V
  arm : BTree V
  w : ℝ

def info : BTree V → Option (Post V)
  | .fork _ (.tip z) _ (t@(.fork ..)) w => some ⟨z,t,w⟩
  | .fork _ (t@(.fork ..)) w (.tip z) _ => some ⟨z,t,w⟩
  | _ => none

def backlog (x u : ℝ) (on c : Bool) :=
  if on then (if 5*x ≤ 8*u then 0 else if 2*x ≤ 5*u then 1 else 2)
  else if c && (10*u ≤ x) then 2 else 3

def backlogOf (t : BTree V) : ℕ :=
  match info t with
  | none => 3
  | some y => backlog t.near (face (Late.near y.arm y.w) (slack y.arm y.w))
      (immediate t) (Late.cherry y.arm)

def only (t : BTree V) := (info t).isSome
def spot : BTree V → ℝ → ℝ
  | .tip _,_ => 0
  | .fork v i a j b,w =>
    let c := Site.mk v i a j b w
    Price.E₂*c.V'+Price.E₃*(c.U-c.V')

def freeFall : BTree V → ℝ → ℝ
  | .tip _,_ => 0
  | .fork v i a j b,w => (Site.mk v i a j b w).U

def token (k : Kind) (n : Note) : Role := ⟨T,C,k,n.state⟩

def chargeAt (k : Kind) (n : Note) := if (token k n).lo then Price.turn' else Price.turn

def onState (k : Kind) (n : Note) : Prop :=
  n.state < k.last + 4 ∧
  (k.plain = false → n.state = 0) ∧
  (Tile.low (token k n).panel:ℝ) ≤ n.angle ∧ n.angle ≤ roof (token k n).panel

def proper (k : Kind) (n : Note) (t : BTree V) (w L : ℝ) :=
    onState k n ∧ n.angle * Late.near t w ≤ max 0 (Late.near t w-L) ∧
    ((token k n).wide → backlogOf t = 0) ∧
    ((token k n).mid → backlogOf t = 1) ∧
    ((token k n).spare → backlogOf t = 2) ∧
    ((token k n).shut → backlogOf t = 3)

variable [DecidableEq V]

def Legal (A : World V ι) (ξ : ℝ) (t : BTree V) (w L : ℝ) (n : Note) :=
  proper (tag A ξ t) n t w L

theorem zero_ok (A : World V ι) (ξ : ℝ) (t : BTree V) (w L : ℝ) :
    Legal A ξ t w L zero := by
  unfold Legal
  cases (tag A ξ t) <;> norm_num [proper,onState,zero,token,Kind.last,Role.wide,Role.mid,
    Role.shut,Role.spare,Role.panel,Role.lo,Role.banded,Tile.low,Tile.roof]

namespace Legal
variable {A : World V ι} {t : BTree V} {ξ w L : ℝ} {n : Note}
variable (h : Legal A ξ t w L n)
include h

theorem within : onState (tag A ξ t) n := h.1
theorem fraction : 0 ≤ n.angle ∧ n.angle ≤ 7/10 := by
  have e := h.within
  have p := Tile.partitions (token (tag A ξ t) n).panel
  exact ⟨le_trans (by exact_mod_cast p.1) e.2.2.1,
    e.2.2.2.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr p.2.2)⟩

theorem shut (no : ¬(token (tag A ξ t) n).lo) : n.angle = 0 := by
  have r := h.within.2.2.2
  rw [Role.panel,ite_eq_right no] at r
  exact le_antisymm (by simpa [roof] using r) h.fraction.1

theorem terminal (e : tag A ξ t = C ∨ tag A ξ t = T) : n = zero := by
  have val := h.within
  have z : n.state = 0 := val.2.1 (by rcases e with e|e <;> rw [e] <;> rfl)
  have q := h.shut (by simp [token,Role.lo,Role.banded,z])
  cases n;exact congrArg₂ Note.mk z q
end Legal
end
end DD.Weave
