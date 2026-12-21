import Word3.Routes
import Word3.ProbeReadout

/-! Dense entry requested by one original record. This specification
can be grouped by origin, left direct label, translation and coset.
Availability of the whole indexed function is not a machine step. -/
noncomputable section
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option autoImplicit false
namespace Word3.Seed
open Probe Probe.Axes Routes Orbit
open scoped Classical

variable {κ p m a v t j : ℕ} [Fact p.Prime] {α : Type}

abbrev Output (p m a v : ℕ) (α : Type) := Buffer α p (directRows p m (a*v))
    (Fin (a*v)) (HeaderSpace p (25*m)) (SourceEnd p (25*m))

def initial (s : Kit κ p m a) (L : Physical p m (a*v) α t) (fa fb : α → ℤ)
    (hj : j ≤ bitsPer p m (a*v)) : Output p m a v α :=
  fun ⟨c,e,f⟩ =>
    let x := frame (L.z c).1.2 (L.z c).2.1 f
    let r := ids s.route x
    let z := marks s.route x
    let q := (L.z c).1.1 + (L.z c).1.1 - e
    let τ := origin q
    let ξ := nameOf q
    let R := candidate s.block (a*v)
    let F := shift R hj (back hj ξ)
    ReadTable.eval s.toStock (s.prime.axes (Fin t))
      (Post.leftBank (mass L.left L.x fa e) (offsets s.block r))
      (fun w u => Post.rightBank (rightTable L.right L.y fb e τ hj (back hj ξ) u)
        (offsets s.block r) w)
      F (Post.heads p s.block z) (Post.slots s.serial z)
      (Post.labels s.block z + F (front hj ξ)) (L.z c).2.2

theorem supplied (s : Kit κ p m a) (L : Physical p m (a*v) α t) (fa fb : α → ℤ)
    (hj : j ≤ bitsPer p m (a*v)) :
    Seeded s.block (candidate s.block (a*v)) L fa fb s.serial hj (initial s L fa fb hj) := by
  intro c _ e f
  let x := frame (L.z c).1.2 (L.z c).2.1 f
  refine ⟨ids s.route x, marks s.route x,valid s.route x,?_⟩
  unfold initial
  dsimp only
  rw [ReadTable.eval_eq]
  rfl

def result [DecidableEq α] (s : Kit κ p m a) (L : Physical p m (a*v) α t)
    (fa fb : α → ℤ) (hj : j ≤ bitsPer p m (a*v)) : Output p m a v α :=
  adjust s.block (candidate s.block (a*v)) L (rightAt p m (a*v)) (leftAt p m (a*v) t)
    fa fb hj (initial s L fa fb hj)

theorem correct [DecidableEq α] (s : Kit κ p m a) (L : Physical p m (a*v) α t)
    (fa fb : α → ℤ) (hj : j ≤ bitsPer p m (a*v))
    (c : α) (hc : c ∈ L.target) (e : Direct p (directRows p m (a*v)))
    (f : Probe.Axes.Full p (25*m) (a*v)) :
    result s L fa fb hj (c,e,f) = Probe.Cell L fa fb c e f :=
  all_cells s.block _ L _ _ fa fb s.serial hj s.valid
    (by have := s.cfg.psize; omega) _ (supplied s L fa fb hj) c hc e f

end Word3.Seed
