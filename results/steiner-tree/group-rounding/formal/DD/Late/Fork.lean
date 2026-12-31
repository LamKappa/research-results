import DD.Late.Debit
/-! Four possibilities at a fork. Simultaneous downward opportunities
are evaluated against the very same two sets of three-mode prices. -/
namespace DD.Late
open Port
noncomputable section
variable {M N : Prop} [Decidable M] [Decidable N]
    {p q : Port} {x y w L T A B r P Q : ℝ}

def plain (M N : Prop) [Decidable M] [Decidable N] (x y w : ℝ) :=
  if M then (if N then 0 else x) else (if N then y else w)

def opposed (M N : Prop) [Decidable M] [Decidable N] :=
  (if M then (if N then (0:ℝ) else 1) else (if N then 1 else 0))

def route (M N : Prop) [Decidable M] [Decidable N] (p q : Port) (x y : ℝ) :=
  if M then
    if N then max 0 (max (p.premium-q.wait) (q.premium-p.wait))
    else max 0 (x-p.wait)
  else if N then max 0 (y-q.wait) else 0

theorem route_nonneg (M N : Prop) [Decidable M] [Decidable N] (p q x y) :
    0 ≤ route M N p q x y := by
  unfold route;split_ifs <;> first | exact le_rfl | exact le_max_left ..

def payout (M N : Prop) [Decidable M] [Decidable N] (left right : ℝ) :=
  if M then (if N then 0 else right) else (if N then left else 0)

def costAt (M N : Prop) [Decidable M] [Decidable N] (x y w T₁ T₂ A B r : ℝ) :=
  plain M N x y w - payout M N T₁ T₂ - max 0 (r-(T₁+T₂+A+B))

theorem loss_cap {u v : ℝ} (h : u ≤ v) (r : ℝ) :
    max 0 (r-v) ≤ max 0 (r-u) := max_le_max le_rfl (by linarith)

theorem fork (u : Plan p M x y A P) (v : Plan q N y x B Q)
    (hp : (p.join q).lawful) (hw : 0 ≤ w) (hl : 0 ≤ L)
    (access : M ∨ N → (p.join q).wait ≤ min x y)
    {t1 t2 : ℝ} (a : 0 ≤ t1) (b : 0 ≤ t2)
    (h1 : t1 ≤ min x y) (h2 : t2 ≤ min x y)
    (e1 : 0 < t1 → t1 ≤ y-w-L) (e2 : 0 < t2 → t2 ≤ x-w-L)
    (cost : r ≤ route M N p q x y) :
    Plan ((p.join q).edge w) (M ∨ N) (w+min x y) L (t1+t2)
      (P+Q+costAt M N x y w t1 t2 A B r) := by
  have u0 := u.nonneg
  have v0 := v.nonneg
  have t0 := add_nonneg a b
  by_cases m : M
  · by_cases n : N
    · rw [route,ite_eq_left m,ite_eq_left n] at cost
      apply (fork_wet u v m n hp hw (access (.inl m)) t0 cost).up
      rw [costAt,plain,payout,ite_eq_left m,ite_eq_left n,ite_eq_left m,ite_eq_left n]
      linarith [loss_cap (show A+B ≤ t1+t2+A+B by linarith) r]
    · rw [route,ite_eq_left m,ite_eq_right n] at cost
      have hp' : (q.join p).lawful := by rw [join_comm];exact hp
      have land : (q.join p).wait ≤ min x y := by rw [join_comm];exact access (.inl m)
      have z := fork_drop (M:=N) (N:=M) v u m hp' hw hl land cost b
          (le_add_of_nonneg_left a) h2 e2
      rw [join_comm,or_comm] at z
      apply z.up
      rw [costAt,plain,payout,ite_eq_left m,ite_eq_right n,ite_eq_left m,ite_eq_right n]
      linarith [loss_cap (show t1+t2+A ≤ t1+t2+A+B by linarith) r]
  · by_cases n : N
    · rw [route,ite_eq_right m,ite_eq_left n] at cost
      apply (fork_drop u v n hp hw hl (access (.inr n)) cost a
        (le_add_of_nonneg_right b) h1 e1).up
      rw [costAt,plain,payout,ite_eq_right m,ite_eq_left n,ite_eq_right m,ite_eq_left n]
      linarith [loss_cap (show t1+t2+B ≤ t1+t2+A+B by linarith) r]
    · rw [route,ite_eq_right m,ite_eq_right n] at cost
      rw [costAt,plain,payout,ite_eq_right m,ite_eq_right n,ite_eq_right m,ite_eq_right n,
        max_eq_left (show r-(t1+t2+A+B) ≤ 0 by linarith),sub_zero,sub_zero]
      exact fork_dry u v m n hp hw t0
end
end DD.Late
