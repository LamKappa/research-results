import Word3.BatchSite
import Word3.BatchMagnitude
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 900
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 120000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
namespace Task
variable (x : Task T w)
def hKey (c : ℤ) (f : x.U) := Post.heads p T.block (x.marks c f)
def oKey (c : ℤ) (f : x.U) := Post.slots T.serial (x.marks c f)
def qKey (u : x.Chunk) (c : ℤ) (f : x.U) :=
  Post.labels T.block (x.marks c f) + x.column u (x.lead c u.1.1)

def posted (u : x.Chunk) (c : ℤ) (f : x.U) :=
  x.answer u (x.hKey c f) (x.oKey c f) (x.qKey u c f) (x.data.z c).2.2

theorem owner_read (c : ℤ) (g : x.A) (f : x.U) :
    x.result (c,g,f) = x.posted (x.owner c g f) c f := by
  rfl

theorem magnitude (c : ℤ) (g : x.A) (f : x.U) :
    (x.result (c,g,f)).natAbs ≤ (x.n+2)^(2*w+16) := by
  rw [x.owner_read]
  exact x.value_bound _ _ _ _ _

def fetch (U : Panel.Engine T) (u : x.Chunk) (c : ℤ) (f : x.U) :=
  address U.alpha (x.hKey c f) (x.oKey c f) (x.qKey u c f) (x.data.z c).2.2

theorem fetch_bound (U : Panel.Engine T) (u : x.Chunk) (c : ℤ) (f : x.U) :
    x.fetch U u c f < x.cap U :=
  (Panel.address_bounds U.alpha _ _ _ _).2

theorem lookup {U : Panel.Engine T} {u : x.Chunk} {B : ℕ} {y : Store}
    (h : x.Slab U u B y) {c : ℤ} {g : x.A} {f : x.U} (e : x.owner c g f = u) :
    y (B+x.fetch U u c f) = x.result (c,g,f) := by
  subst u
  rw [x.owner_read]
  exact h _ _ _ _

end Task
end Word3.DenseJob
