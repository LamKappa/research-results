import Word3.BatchPrepare

/-! A group writes only locations whose first provider and coset agree
with the current group. The source is the live transformed slab. -/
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

variable (u : x.Chunk) (r : x.Request)

def item := x.c r.1.val
def cell := x.location (x.item r) u.1.1 r.2
def part := x.owner (x.item r) u.1.1 r.2
def hit := x.gid (x.part u r) = x.gid u
def payload := x.posted u (x.item r) r.2

theorem group_eq : x.hit u r ↔ x.part u r = u :=
  ⟨fun h => x.enumeration.injective (Fin.ext h),fun h => congrArg x.gid h⟩

theorem payload_eq (h : x.hit u r) : x.payload u r = x.result (x.item r,u.1.1,r.2) := by
  have hz := x.owner_read (x.item r) u.1.1 r.2
  change _ = x.posted (x.part u r) _ _ at hz
  rw [(x.group_eq u r).mp h] at hz
  exact hz.symm

theorem payload_small : (x.payload u r).natAbs ≤ x.mag :=
  x.value_bound u _ _ _ _

theorem cell_bound_at : x.cell u r < x.cells := x.location_bound (x.target r) _ _

theorem exact_slot {v : x.Chunk} {q : x.Request}
    (eq : x.cell u r = x.cell v q) :
    r=q ∧ u.1.1=v.1.1 := by
  obtain ⟨h₀,h₁,h₂⟩ := x.location_inj (x.target r) (x.target q)
    (g:=u.1.1) (f:=r.2) (r:=v.1.1) (u:=q.2) eq
  exact ⟨Prod.ext (Fin.ext (x.orderC.inj r.1.isLt q.1.isLt h₀)) h₂,h₁⟩

theorem single {v : x.Chunk} {q : x.Request} (ha : x.hit u r) (hb : x.hit v q)
    (eq : x.cell u r = x.cell v q) : u=v := by
  obtain ⟨rfl,h⟩ := x.exact_slot u r eq
  apply ((x.group_eq u r).mp ha).symm.trans
  refine Eq.trans ?_ ((x.group_eq v r).mp hb)
  unfold part
  rw [h]

def put (start : ℕ) (m : Store) :=
  if x.hit u r then Ram.set m (start+x.cell u r) (x.payload u r) else m

theorem put_at (start : ℕ) (m : Store) (active : x.hit u r) :
    x.put u r start m (start+x.cell u r) = x.payload u r := by
  rw [put,ite_eq_left active,set_same]

theorem put_keep {start j : ℕ} (m : Store) (h : x.hit u r → j ≠ start+x.cell u r) :
    x.put u r start m j = m j := by
  unfold put
  split
  · rename_i e
    exact set_ne _ _ (h e)
  · rfl

end Task
end Word3.DenseJob
