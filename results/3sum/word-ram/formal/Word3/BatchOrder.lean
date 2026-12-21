import Word3.BatchSlab
import Word3.ShiftAccess

/-! The group number and readback loop index use explicit mixed
radices. In particular the full high label is never rescanned for
each of its direct prefixes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 140000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

def product {A B : Type} {a b : ℕ} (f : A ≃ Fin a) (g : B ≃ Fin b) :
    (A × B) ≃ Fin (a*b) :=
  (Equiv.prodCongr f g).trans finProdFinEquiv

namespace Task
variable (x : Task T w)
abbrev rest := Fintype.card (Dims.Full p (25*m)) ^ x.l
def reads := x.data.target.card * x.rest
abbrev Request := Fin x.data.target.card × x.U

def enumeration :=
  product (product (Numbering.labels p x.d)
    (product (Numbering.labels 2 x.d) (Numbering.vectors (Equiv.refl (Fin T.block.batches)) x.l)))
    (Numbering.labels 2 (x.W-x.j))

def requestOrder :=
  product (Equiv.refl (Fin x.data.target.card)) (Numbering.vectors (Fintype.equivFin (Dims.Full p (25*m))) x.l)

def gid (z : x.Chunk) := (x.enumeration z).val
def rid (r : x.Request) := (x.requestOrder r).val



theorem request_count : p^x.d*x.rest = p^x.h := by
  let b : x.A × x.U ≃ Fin (p^x.d*x.rest) := product (Numbering.labels p x.d)
    (Numbering.vectors (Fintype.equivFin (Dims.Full p (25*m))) x.l)
  let e := b.symm.trans ((highMap p m x.l).toEquiv.symm.trans (Numbering.labels p x.h))
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))

theorem target (r : x.Request) : x.c r.1.val ∈ x.data.target := x.orderC.member r.1.isLt

theorem represented {z : ℤ} (hz : z ∈ x.data.target) :
    ∃ i : Fin x.data.target.card, x.c i.val = z := by
  obtain ⟨i,u,e⟩ := List.mem_map.mp (x.orderC.mem_iff.mpr (Finset.mem_toList.mpr hz))
  exact ⟨⟨i,List.mem_range.mp u⟩,e⟩

end Task
end Word3.DenseJob
