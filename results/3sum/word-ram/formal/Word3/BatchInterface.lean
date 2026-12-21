import Word3.BatchCharge
import Word3.LinkPayments
import Word3.Pairs

/-! Link the dense task with the ordered labels, per-source weights
and primary-position output numbers used by the correction program. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

namespace Task
variable (x : Task T w)

def array : Link.Array x.panel.Cell where
  valid p := p.1 ∈ x.data.target
  atWord p := x.location p.1 p.2.1 p.2.2
  inj := by
    rintro ⟨c,r,f⟩ hc ⟨c',r',f'⟩ hc' e
    obtain ⟨rfl,rfl,rfl⟩ := x.location_inj hc hc' (g:=r) (r:=r') (f:=f) (u:=f') e
    rfl

def deltaBound := (x.n+2)^(w+w)
def mag := (x.n+2)^(2*w+16)

theorem room (i) (hi : x.array.valid i) : x.array.atWord i < x.cells :=
  x.location_bound hi _ _

theorem margin (a) (ha : a ∈ x.data.left) (b) (hb : b ∈ x.data.right) :
    (x.fa a * x.fb b).natAbs ≤ x.deltaBound := by
  rw [Int.natAbs_mul,deltaBound,pow_add]
  exact Nat.mul_le_mul (x.leftSize a ha) (x.rightSize b hb)

end Task

variable {Q : X → Task T w}

structure Interface (C : Context X) (Q : X → Task T w) : Prop where
  size : ∀ x, (Q x).n = C.n x
  depth : Width C (fun x => (Q x).v)
  room : NatFast C (fun x => (Q x).cells)
  src : Link.Source C (fun x => (Q x).panel)
  pay : Link.Payments C (fun x => (Q x).panel) (fun x => (Q x).array)
    (fun x => (Q x).fa) (fun x => (Q x).fb) (fun x => (Q x).deltaBound)

namespace Interface
variable (h : Interface C Q)
include h

theorem pull (f : Embeds E C π) : Interface E (Q ∘ π) := by
  refine ⟨fun y => (h.size _).trans (f.n y).symm,h.depth.pull f,f.nat h.room,h.src.pull f,
    fun _ _ t _ _ => t,fun y => (Q (π y)).margin,?_,?_,?_⟩
  · exact fun z => h.pay.first (f.chain z)
  · exact fun z => h.pay.second (f.chain z)
  · exact fun z => h.pay.locate (f.chain z)

theorem merge : Width C (fun x => (Q x).j) := Panel.select_width h.src.a h.src.v
theorem suffix : Width C (fun x => (Q x).W - (Q x).j) := h.src.len.sub h.merge.read
theorem count : NatFast C (fun x => (Q x).count) := h.src.left.count.add h.src.right.count
theorem groups : NatFast C (fun x => (Q x).batches) :=
  ((h.src.d.capacity p).mul ((h.src.d.capacity 2).mul
    (h.src.a.capacity T.block.batches))).mul (h.suffix.capacity 2)
theorem remaining : NatFast C (fun x => (Q x).rest) :=
  h.src.a.capacity (Fintype.card (Dims.Full p (25*m)))
theorem visits : NatFast C (fun x => (Q x).reads) :=
  h.src.target.count.mul h.remaining

theorem capacity (U : Panel.Engine T) : NatFast C (fun x => (Q x).cap U) :=
  Panel.capacity (p:=p) (m:=m) (k:=k) (i:=U.i) (j:=U.j) (a:=U.a) (b:=U.b) (c:=U.c)
    (o:=U.o) h.depth h.src.v

end Interface
end Word3.DenseJob
