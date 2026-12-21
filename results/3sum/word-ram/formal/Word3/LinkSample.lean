import Word3.LinkDescriptor
import Word3.LinkNumber
import Word3.LinkCheck

/-! All row orders for one sparse pass. Only the mathematical lane maps
and the actual lists of primary positions enter. This specification gives
no precomputed index, match, count, address map, or correction. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}

structure Sample (α : Type) {p k : ℕ} (b : Fixed p k) where
  d : ℕ
  a : ℕ
  v : ℕ
  L : AxisLane α p d k a v
  ids : Fin a → Fin b.batches
  R : Shifts.Rows (Fin a) (ell p d) k
  g : Name p d
  t : Fin a → Tag k
  τ : Origin d
  ξ : ℕ → α
  η : ℕ → α
  ζ : ℕ → α
  orderA : Indexes L.left ξ
  orderB : Indexes L.right η
  orderC : Indexes L.target ζ

namespace Sample
variable (s : Sample α b)

abbrev U := FreeStrings b.design s.R s.g s.t
abbrev PacketType := Packet b.design s.R s.g s.t α
def adapt := adapter p b s.ids s.R s.g s.t
def r := rightCode p s.d k s.a
def l := leftCode p s.d k s.a s.v
def left := ticketAt b.design s.R s.g s.t s.ξ
def req := requestAt s.g s.ζ
def q (i j : ℕ) : Query α s.g := (s.req i,s.η j)
def ret (i j e : ℕ) : s.PacketType := (s.q i j,s.left e)

def requestsN := (requests s.L s.g).card
def ticketsN := (tickets (U:=s.U) s.L s.g).card
def rightN := s.L.right.card

def rightWord (j : ℕ) := s.r.value (offerKey s.L s.adapt (s.η j))
def leftWord (e : ℕ) := s.l.value (storedKey s.L s.adapt s.g (s.left e))
def queryWord (i : ℕ) := s.r.value (askKey s.L s.adapt s.τ s.g (s.req i))
def findWord (i j : ℕ) := s.l.value (known s.L s.adapt s.τ s.g (s.q i j))
def accept (i j e : ℕ) := verify b s.ids s.R s.g s.t s.L s.τ (s.ret i j e)
def dest (i j e : ℕ) := out b s.ids s.R s.g s.t s.L s.τ (s.ret i j e)

def rightTab (base : ℕ) := allot 24 base s.rightN s.r.width s.rightWord
def leftTab (base : ℕ) := allot 32 (s.rightTab base).stop s.ticketsN s.l.width s.leftWord

def count := (returned b s.ids s.R s.g s.t s.L s.τ).card
def work (full : Bool) := effort s.L s.adapt s.τ s.g s.r s.l full

omit [Fact p.Prime] in
theorem sizeLeft :
    s.ticketsN = s.L.left.card * Fintype.card (Toggle s.g × s.U) := by
  rw [ticketsN,tickets,card_product,card_univ]

omit [Fact p.Prime] in
theorem sizeTarget : s.requestsN = s.L.target.card * Fintype.card (Probe.Static s.g) := by
  rw [requestsN,requests,card_product,card_univ]

omit [Fact p.Prime] in
theorem leftOrder : Indexes (tickets (U:=s.U) s.L s.g) s.left :=
  ticket_order b.design s.R s.g s.t s.orderA

omit [Fact p.Prime] in
theorem reqOrder : Indexes (requests s.L s.g) s.req :=
  request_order s.g s.orderC

theorem tables (base : ℕ) : tight (s.rightTab base) (s.leftTab base) :=
  ⟨allot_compact ..,allot_compact ..,rfl⟩

theorem rightRows (base : ℕ) :
    Link.Rows (s.rightTab base) s.L.right s.r (offerKey s.L s.adapt) s.η :=
  ⟨s.orderB,rfl,fun _ _ => rfl⟩

theorem leftRows (base : ℕ) :
    Link.Rows (s.leftTab base) (tickets s.L s.g) s.l (storedKey s.L s.adapt s.g) s.left :=
  ⟨s.leftOrder,rfl,fun _ _ => rfl⟩

theorem span_bound (base : ℕ) :
    (s.leftTab base).stop ≤ base + widthWork s.r.width s.l.width *
      (2+s.rightN+s.ticketsN) := s.tables base |>.span_le

end Sample
end Word3.Probe.Link
