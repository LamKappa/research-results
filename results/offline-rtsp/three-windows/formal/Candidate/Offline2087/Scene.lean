import Candidate.Offline2087.LowPrize
import Candidate.Offline2087.Twin

/-! Weighted input to a parametric run. Passing to integer prizes is
a change of units. The two prices and the set of already paid physical
edges are part of the statement of every two-point representation. -/
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment

structure Scene (V : Type) where
  vs : List V
  root : V
  pay : V → Nat
  test : Test (Edge V)

namespace Scene
variable {V : Type} (b : Scene V)

def reward (x : V) := (b.pay x:Rat)
def atPrice (u : Rat) : Instance V := ⟨b.vs,b.root,b.reward,b.test.c,u⟩

def mass (C : Side V) := (b.vs.map (fun v => if C v then b.pay v else 0)).sum
def pot := (b.vs.map b.pay).sum
def span (k : Nat) := 16^k*(1+b.pot)
def steps := 3*b.vs.length+1
def limit := 2^(20*(b.vs.length+1))*(1+b.pot)

structure Ready : Prop where
  full : ∀ v, v ∈ b.vs
  nd : b.vs.Nodup
  fees : ∀ e, 0 ≤ b.test.c e
  catalogue : b.test.l = complete b.vs
  width : b.limit ≤ b.test.B

theorem int_sum {A : Type} (l : List A) (f : A → Nat) :
    ((l.map f).sum:Rat) = sumOn l (fun v => (f v:Rat)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((f a+(l.map f).sum:Nat):Rat) = (f a:Rat)+sumOn l _
    rw [Rat.natCast_add,ih]

theorem reward_int (C : Side V) : (b.mass C:Rat)=region b.vs b.reward C := by
  rw [mass,int_sum]
  apply sumOn_congr;intro v _
  unfold reward;split <;> rfl

theorem sum_int : (b.pot:Rat)=sumOn b.vs b.reward := int_sum ..

theorem mass_le (C : Side V) : b.mass C ≤ b.pot := by
  apply Rat.natCast_le_natCast.mp
  rw [reward_int,sum_int]
  apply sumOn_mono;intro v _
  split
  · exact Rat.le_refl
  · exact Rat.natCast_nonneg

theorem scale_le (k : Nat) : 2^k ≤ b.span k := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    unfold span at *
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm (16^k)]
    omega

theorem next (k : Nat) : b.span (k+1) = 16*b.span k := by
  rw [span,span,Nat.pow_succ,Nat.mul_comm (16^k),Nat.mul_assoc]

variable {b}

theorem Ready.data (u : b.Ready) {t : Rat} (p : 0 ≤ t) :
    (b.atPrice t).Input :=
  ⟨u.full,u.nd,u.fees,fun _ => Rat.natCast_nonneg,p⟩

theorem Ready.fits (u : b.Ready) {k : Nat} (n : k ≤ b.steps) :
    16*b.span k ≤ b.test.B := by
  apply Nat.le_trans _ u.width
  rw [←next,span,limit]
  apply Nat.mul_le_mul_right
  rw [show (16:Nat)=2^4 by decide,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold steps at n;omega)

variable [DecidableEq V]

omit [DecidableEq V] in
theorem Ready.simple (u : b.Ready) : b.test.l.Nodup := by
  rw [u.catalogue];exact simple_edges u.nd

omit [DecidableEq V] in
theorem Ready.member (u : b.Ready) (e : Edge V) : e ∈ b.test.l := by
  rw [u.catalogue];exact in_complete.mpr ⟨u.full _,u.full _⟩

end Scene

variable {V : Type}
def book (b : Scene V) (α β : Rat) (s t : State V) (k : Nat) :=
  ∀ e, b.test.Twin α β s.bought k (b.span k) (Quota.load s.dual e) (Quota.load t.dual e)

structure Parallel (b : Scene V) (α β : Rat) (s t : State V) (k : Nat) : Prop where
  groups : t.groups=s.groups
  bought : t.bought=s.bought
  stops : t.asleep=s.asleep
  run : (b.atPrice α).Accurate s
  replay : (b.atPrice β).Accurate t
  loads : book b α β s t k
  funds : ∀ C ∈ s.groups, C b.root=false →
    b.test.Twin α β s.bought k (b.span k) ((b.atPrice α).bank s C) ((b.atPrice β).bank t C)

theorem begin_run [DecidableEq V] {b : Scene V} {α β : Rat} (u : b.Ready)
    (p : 0 ≤ α) (q : 0 ≤ β) :
    Parallel b α β (empty b.vs) (empty b.vs) 0 := by
  refine ⟨rfl,rfl,rfl,Instance.initial_accurate (u.data p),
    Instance.initial_accurate (u.data q),fun _ => Test.Twin.zero ..,?_⟩
  intro C _ _
  have d (x : Rat) : (b.atPrice x).bank (empty b.vs) C=x*(b.mass C:Rat) := by
    rw [Instance.bank]
    change x*region b.vs b.reward C-0=_
    rw [b.reward_int];grind
  rw [d,d]
  exact (Test.Twin.from_int _ _ _ _ (b.mass C)).relax
    (by rw [Scene.span,Nat.pow_zero,Nat.one_mul];have := b.mass_le C;omega)

end Offline2087.Growth
