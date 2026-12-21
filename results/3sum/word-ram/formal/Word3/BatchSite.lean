import Word3.BatchSizes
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
def query (c : ℤ) (f : x.U) := frame (x.data.z c).1.2 (x.data.z c).2.1 f
def marks (c : ℤ) (f : x.U) := Routes.marks T.route (x.query c f)
def lead (c : ℤ) (g : x.A) :=
  let r := (x.data.z c).1.1
  front x.level (nameOf (r+r-g))
def args (u : x.Chunk) (c : ℤ) (f : x.U) :=
  let z := x.marks c f
  (Post.heads p T.block z,Post.slots T.serial z,
    Post.labels T.block z + x.column u (x.lead c u.1.1),(x.data.z c).2.2)

end Task
end Word3.DenseJob
