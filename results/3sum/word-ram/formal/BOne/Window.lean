import BOne.Protect
import BOne.Caller

/-! The common weighted projection call. A source bank contains one
row per original position, and a separately stored list of primaries.
Only the protected part of the caller can be read through the local
port. Neither weights at nonkeys nor the projection matrix are passed
as extra inputs. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
namespace BOne.Window
open Word3 Word3.Ram Word3.Rank.Deploy
open BOne.Size (order)
variable {κ p m k w U : ℕ} [Fact p.Prime]
variable {T : Setup.Rig κ p m k}

def gate := header order+34

theorem order_of (j : Job p order) :
    22 ≤ header order ∧ gate < reps order ∧ reps order ≤ j.O ∧
      j.O + 4*j.total = j.M ∧ j.M ≤ j.tmp ∧ 22 ≤ j.tmp := by
  obtain ⟨_,h,o,g,l,v,t,y⟩ := j.field_order
  have he : 22 ≤ header order := by unfold header;omega
  exact ⟨he,by unfold gate;omega,o,rfl,by omega,by omega⟩

abbrev Original (p m κ w : ℕ) [Fact p.Prime] :=
  Physical.Task p m order (Size.fixedBase κ) κ w Size.invSlack

abbrev Projection (x : Original p m κ w) (a b c : ℕ) :=
  Rank.Plan p x.job.dim a (b+c)

/-- Exact size promise on the input *of this internal call*. It is
discharged for every prefix by the preceding selector proof. -/
def Small (x : Original p m κ w) {a b c : ℕ} (P : Projection x a b c) :=
  c = 0 ∨
  let D := x.job.D
  let pos := fun v => (P.high v,Rank.middleMap b c P v)
  ∀ u, (Rank.fiber D.left (pos ∘ D.x) u).card ≤ p^order ∧
    (Rank.fiber D.right (pos ∘ D.y) u).card ≤ p^order ∧
    (Rank.fiber D.target (pos ∘ D.z) u).card ≤ p^order

structure Page (T : Setup.Rig κ p m k) (w U : ℕ) where
  x : Original p m κ w
  rounded : x.s = Size.blocks p m k Size.invSlack x.n
  a : ℕ
  b : ℕ
  c : ℕ
  P : Projection x a b c
  high : a ≤ Size.high m x.s
  middle : b ≤ Size.middle m x.s
  tail : c ≤ Size.rest m x.s
  small : Small x (a:=a) (b:=b) (c:=c) P
  src : ℕ
  start : ℕ
  before : x.job.tmp ≤ src
  endAt : src+x.x.a+x.x.b ≤ start
  bound : start ≤ (x.n+2)^4
  f : ℤ → ℤ
  g : ℤ → ℤ
  hf : ∀ i, (f (x.x.A i)).natAbs ≤ (x.n+2)^U
  hg : ∀ i, (g (x.x.B i)).natAbs ≤ (x.n+2)^U

namespace Page
variable (b : Page T w U)
abbrev n := b.x.n
abbrev inst := b.x.x
abbrev j := b.x.job
abbrev D := b.j.D
abbrev depth := b.x.s
abbrev z := b.x.z
def rows := b.inst.c * p^b.j.h
def area := b.z^Physical.Task.reserved
def time := b.z^Physical.Task.steps

structure Stored (b : Page T w U) (y : Store) : Prop where
  given : b.j.Given y
  saved : b.j.Saved y
  labels : b.j.Labels b.b b.c b.P y
  counts : b.j.Counters b.a b.b b.c y
  weights : y (header order+33) = (b.src:ℤ)
  place : y gate = (b.start:ℤ)
  left : ∀ i : Fin b.inst.a, y (b.src+i.val) = b.f (b.inst.A i)
  right : ∀ i : Fin b.inst.b, y (b.src+b.inst.a+i.val) = b.g (b.inst.B i)

def Input (u : Store) := ∃ y, b.Stored y ∧ u = Port.line gate y

def Result (K : ℕ) (y : Store) :=
  ∀ i ∈ Collision.primaries b.inst.C, ∀ e : Rank.Dig p b.a,
    y (K + i.val*p^b.j.h + (Numbering.labels p b.a e).val) =
      b.D.weighted b.P (b.inst.C i) e b.f b.g

theorem control : 22 ≤ gate ∧ gate < b.start := by
  obtain ⟨u,v,l,_,_,_⟩ := order_of b.j
  have hw : b.j.tmp ≤ b.src := b.before
  have he := b.endAt
  have hh := (order_of b.j).2.2.2.2.1
  have ho : b.j.O ≤ b.j.M := b.j.field_order.2.2.2.1
  unfold gate at *
  omega

theorem address {t : ℕ} (ht : b.j.static t) :
    22 ≤ t ∧ t < b.start := by
  have he := b.endAt
  have hw : b.j.tmp ≤ b.src := b.before
  have g := b.control
  have lo : 64 ≤ header order := by unfold header;omega
  unfold Job.static at ht
  unfold gate at g
  omega

theorem top : b.j.tmp ≤ b.start := by have h : b.j.tmp ≤ b.src := b.before;have := b.endAt;omega

theorem intact {x y : Store} (r : Port.Protected b.start x y) :
    b.j.intact x y ∧ ∀ i, b.j.tmp ≤ i → i < b.start → y i = x i :=
  ⟨⟨r.1,fun _ h => r.2 _ (b.address h).1 (b.address h).2⟩,
    fun _ h l => r.2 _ ((order_of b.j).2.2.2.2.2.trans h) l⟩

theorem entries : b.rows ≤ b.z^Seven.memBits :=
  (Nat.mul_le_mul_right _ b.x.ready.admissible.lengthC).trans b.x.cells

end Page
end BOne.Window
