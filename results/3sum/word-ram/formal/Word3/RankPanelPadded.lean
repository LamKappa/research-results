import Word3.RankPanel

/-! Fixed physical row stride for every prefix. If there are fewer
than J.h selected high coordinates, only the initial p^a columns of
each row are read. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Collision
variable {p k a b : ℕ} [Fact p.Prime]

def returnedFixed (J : Job p k) (P : Plan p J.dim a b) (site : ℕ) (f g : ℤ → ℤ)
    (out : Store) : Prop :=
  ∀ i ∈ primaries J.x.C, ∀ e : Dig p a,
    out (site + i.val*p^J.h + (Numbering.labels p a e).val) =
      J.D.weighted P (J.x.C i) e f g

def emitFixed (J : Job p k) (I : Store) (r s w : ℕ) (code : Code)
    (time K work : ℕ) (P : Plan p J.dim a b) (f g : ℤ → ℤ) (m : Store) : Prop :=
  ∃ out t, Run I r s w code m out t ∧ t ≤ time ∧
    J.returnedFixed P (work+K) f g out ∧ J.intact m out ∧
    ∀ i, J.tmp ≤ i → i < work → out i = m i

end Word3.Rank.Deploy.Job
