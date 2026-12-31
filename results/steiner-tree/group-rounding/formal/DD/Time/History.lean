import DD.Time.Access
/-! Convert a bounded sequence of state transitions and emissions to
a polynomial-time list construction. This re-evaluates the prefix for
each index, so no table of implicitly persistent closures is used. -/
namespace DD.Time
open KSum KSum.BT
variable {A B : Type}

def advance (step : A → A) (x : A) : ℕ → A
  | 0 => x
  | n+1 => step (advance step x n)

def history (step : A → A) (out : A → Option B) (n : ℕ) (x : A) :=
  (List.range n).filterMap (fun i => out (advance step x i))

theorem shift (step : A → A) (x : A) (n : ℕ) :
    advance step x (n+1) = advance step (step x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance,ih,advance]

theorem start (step : A → A) (out : A → Option B) (x : A) (n : ℕ) :
    history step out (n+1) x =
      (out x).toList ++ history step out n (step x) := by
  rw [history,history,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
  have eq : (fun y => out (advance step x y)) ∘ Nat.succ =
      fun y => out (advance step (step x) y) := by
    funext i;exact congrArg out (shift ..)
  rw [eq,advance];cases h : out x <;> rfl

variable {Γ : Scope} {S D : Γ.I → Type} [∀ i, Enc (S i)] [∀ i, Enc (D i)]
   {n : Γ.I → ℕ} {x : ∀ i, S i}
   {step : ∀ i, S i → S i} {emit : ∀ i, S i → Option (D i)}

theorem efficient (hn : Fast Γ n) (sn : Small Γ n) (hx : Fast Γ x)
    (h : Fast.IterBound Γ n (fun i => advance (step i) (x i)))
    (hd : ∀ {Θ : Scope} (u : Sub Θ Γ) (t : ∀ i, S (u i)), Fast Θ t →
      Fast Θ (fun i => step (u i) (t i)))
    (he : ∀ {Θ : Scope} (u : Sub Θ Γ) (t : ∀ i, S (u i)), Fast Θ t →
      Fast Θ (fun i => emit (u i) (t i))) :
    Fast Γ (fun i => history (step i) (emit i) (n i) (x i)) := by
  obtain ⟨M,sM,w⟩ := h
  refine (hn.range sn).filterMap
    (fun i j => emit i (advance (step i) (x i) j)) ?_
  intro Θ u j hj bound
  have l (i) : j i ≤ n (u i) := (List.mem_range.mp (bound i)).le
  apply he u
  refine hj.iter ((sn.down u).mono l) (fun i => advance (step (u i)) (x (u i)))
    (hx.via u) ⟨_,sM.down u,fun i k p => w _ k (p.trans (l i))⟩ ?_
  intro Ψ v k _ _ running
  exact hd (u.comp v) _ running

end DD.Time
