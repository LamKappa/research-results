import Word3.RankMarked
import Word3.RankEvaluators

/-! Interface between candidate scoring and the weighted emission and
correction routines. The labels and counters are the trial values. The
compact equality IDs stay private to the selector and are not required
by the weighted kernel. The scratch boundary and both pointer slots are
part of the actual machine state. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Collision
variable {p k a b c : ℕ} [Fact p.Prime]

structure Panel (J : Job p k) (b c : ℕ) (P : Plan p J.dim a (b+c))
    (phase src work : ℕ) (f g : ℤ → ℤ) (m : Store) : Prop where
  fixed : J.Cache m
  offsets : J.Offsets m
  labels : J.Labels b c P m
  counts : J.Counters a b c m
  mode : m (header k+12) = phase
  weights : m (header k+33) = src
  scratch : m (header k+34) = work
  start : J.tmp ≤ src
  limit : src + J.x.a + J.x.b ≤ work
  clear : ∀ i < J.total, m (J.O+3*J.total+i) = 0
  left : ∀ i : Fin J.x.a, m (src+i.val) = f (J.x.A i)
  right : ∀ i : Fin J.x.b, m (src+J.x.a+i.val) = g (J.x.B i)
  binaryA : ∀ a, f a = 0 ∨ f a = 1
  binaryB : ∀ b, g b = 0 ∨ g b = 1

def returned (J : Job p k) (P : Plan p J.dim a b) (site : ℕ) (f g : ℤ → ℤ)
    (out : Store) : Prop :=
  ∀ i ∈ primaries J.x.C, ∀ e : Dig p a,
    out (site + i.val*p^a + (Numbering.labels p a e).val) =
      J.D.weighted P (J.x.C i) e f g

def emit (J : Job p k) (I : Store) (r s w : ℕ) (code : Code)
    (time K work : ℕ) (P : Plan p J.dim a b) (f g : ℤ → ℤ) (m : Store) : Prop :=
  ∃ out t, Run I r s w code m out t ∧ t ≤ time ∧
    J.returned P (work+K) f g out ∧ J.intact m out ∧
    ∀ i, J.tmp ≤ i → i < work → out i = m i

end Word3.Rank.Deploy.Job
