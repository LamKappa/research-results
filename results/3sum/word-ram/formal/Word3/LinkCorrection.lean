import Word3.LinkPair

/-! Streaming over all requests in one named probe pass. No candidate
pair or ticket list is supplied to the program. The two successive
lookups recover them from their physical keys. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {R L : Spec} {A K E H Q : Type} {xs : Finset A} {c : Codec K}
  {f : A → K} {item : ℕ → A} [DecidableEq K]
  {ys : Finset E} {l : Codec H} {y : E → H} {ticket : ℕ → E} [DecidableEq H]

variable {V : Type} [AddCommMonoid V] (P : V → Store → Prop) (used : V → ℕ)

def PAt (i : ℕ) (v : V) := AtRow (P v) i
def turn (q l a : Code) := Code.seq q (both l a)
def fullPass (q l a : Code) := sweep (turn q l a)
def fullTime (R L : Spec) (d₁ d₂ d₃ M H W : ℕ) :=
  3 + M*(d₁+inspectTime R.d+77) + H*(d₂+inspectTime L.d+210) + W*(d₃+205)

theorem fullTime_exact (R L : Spec) (d₁ d₂ d₃ M : ℕ) (h w : ℕ → ℕ) :
    loopTime M (fun i => d₁ + eachCost R L d₂ d₃ (h i) (w i) + 1) =
    fullTime R L d₁ d₂ d₃ M ((List.range M).map h).sum ((List.range M).map w).sum := by
  induction M with
  | zero => simp [loopTime,fullTime]
  | succ i ih =>
    unfold loopTime fullTime at ih ⊢
    simp only [eachCost,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton] at ih ⊢
    linear_combination ih

theorem turn_run (hr : R.a=24) (hl : L.a=32) (here : 40 ≤ R.C)
    (tab : Rows R xs c f item) (ts : Rows L ys l y ticket) (k : K) (lookup : A → H)
    (right left act : Code) (d₁ d₂ d₃ δ : ℕ) (effect : A → E → V)
    (stableR : Calm P 24) (stableL : Calm P 32)
    (consume : ∀ a e v, used (v+effect a e) ≤ used v + δ)
    (first : ∀ v, RequestKey (P v) D R right d₁ i (c.value k))
    (prep : ∀ j < R.N, item j ∈ xs → f (item j)=k → ∀ v,
      KeyFor (PAt P i v) D R L left d₂ j (l.value (lookup (item j))))
    (step : ∀ j < R.N, item j ∈ xs → f (item j)=k →
      ∀ x : Store, x 31 = ((j+1:ℕ):ℤ) → x 26 = (R.C:ℤ) →
      ∀ e < L.N, ticket e ∈ ys → y (ticket e) = lookup (item j) →
      Apply (outer (PAt P i) R x) used (cursor 32) act D L.C L.N e d₃ δ (effect (item j) (ticket e))) :
    Body P used D (turn right left act) i
      (d₁+eachCost R L d₂ d₃ (Radix.search c xs f k).items.length (tally xs c f k ys l y lookup)+1)
      (δ * tally xs c f k ys l y lookup) (totalFor xs c f k ys l y lookup effect) := by
  intro v m fit live h18 cap
  obtain ⟨n,t₀,r₀,ht,pn,hn,_,key,t,h⟩ := first v m live fit h18
  have st (a : ℕ) (ha : Calm P a) (hc : 18 < a) : Calm (PAt P i) a := by
    intro v m n hp he
    exact ⟨ha _ _ _ hp.1 he,(he 18 le_rfl (by omega)).trans hp.2⟩
  obtain ⟨u,t₁,r₁,c₁,⟨pu,hu⟩,_⟩ :=
    both_run (PAt P i) used h (r₀.safe fit) hr hl here tab ts k key lookup left act d₂ d₃ δ
      effect (st 24 stableR (by decide)) (st 32 stableL (by decide)) consume prep step v ⟨pn,hn⟩ cap
  exact ⟨_,_,r₀.seq r₁,by omega,pu,hu⟩

omit [DecidableEq K] in
theorem debit_total (xs : Finset A) (c : Codec K) (f : A → K) (k : K)
    (ys : Finset E) (l : Codec H) (y : E → H) (lookup : A → H) (δ : ℕ)
    (effect : A → E → V) (consume : ∀ a e v, used (v + effect a e) ≤ used v + δ) (v : V) :
    used (v + totalFor xs c f k ys l y lookup effect) ≤
      used v + δ * tally xs c f k ys l y lookup := by
  rw [← total_for_const]
  apply sum_used
  intro a _ z
  exact sum_used used _ _ _ (fun e _ => consume a e) z

end Word3.Probe.Link
