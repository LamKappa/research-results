import Word3.RankProgress

/-! The public-to-neighbor output contract for one carry. A flag is 1
iff some *different source value* on the same side has this full label.
Duplicates of a value all receive the same bit. The target span is zero. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Grouped
variable {p k a b c : ℕ} [Fact p.Prime]

structure Marked (J : Job p k) (P : Plan p J.dim a b) (m : Store) : Prop where
  left : ∀ i : Fin J.x.a, m (J.O+3*J.total+i.val) =
    ↑(Word3.Labels.collides (keys J.x.A) (P.full ∘ J.D.x) (J.x.A i)).toNat
  right : ∀ i : Fin J.x.b, m (J.O+3*J.total+(J.x.a+i.val)) =
    ↑(Word3.Labels.collides (keys J.x.B) (P.full ∘ J.D.y) (J.x.B i)).toNat
  target : ∀ i : Fin J.x.c, m (J.O+3*J.total+(J.x.a+J.x.b+i.val)) = 0

structure Delivered (J : Job p k) (P : Plan p J.dim J.h (J.l+J.t)) (m out : Store) : Prop where
  kept : J.unchanged m out
  labels : J.Labels J.l J.t P out
  flags : J.Marked P out

end Word3.Rank.Deploy.Job
