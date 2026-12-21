import Word3.LinkCorrection

/-! One instruction tree over all request positions. The prices on the
right are charged at actual physical matches, and the third callback
at actual ticket returns. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {R L : Spec} {A K E H Q : Type} {xs : Finset A} {c : Codec K}
  {f : A → K} {item : ℕ → A} [DecidableEq K]
  {ys : Finset E} {l : Codec H} {y : E → H} {ticket : ℕ → E} [DecidableEq H]

variable {V : Type} [AddCommMonoid V] (P : V → Store → Prop) (used : V → ℕ)

theorem run_full (hr : R.a=24) (hl : L.a=32) (here : 40 ≤ R.C) (hw : 18 < D.words)
    (tab : Rows R xs c f item) (ts : Rows L ys l y ticket)
    (qs : Finset Q) (req : ℕ → Q) (ord : ((List.range N).map req).Perm qs.toList)
    (k : Q → K) (lookup : Q → A → H)
    (right left act : Code) (d₁ d₂ d₃ δ : ℕ) (effect : Q → A → E → V)
    (steadyP : ∀ v, steady (P v)) (stableR : Calm P 24) (stableL : Calm P 32)
    (consume : ∀ q a e v, used (v+effect q a e) ≤ used v + δ)
    (first : ∀ i < N, ∀ v, RequestKey (P v) D R right d₁ i (c.value (k (req i))))
    (prep : ∀ i < N, ∀ j < R.N, item j ∈ xs → f (item j)=k (req i) → ∀ v,
      KeyFor (PAt P i v) D R L left d₂ j (l.value (lookup (req i) (item j))))
    (step : ∀ i < N, ∀ j < R.N, item j ∈ xs → f (item j)=k (req i) →
      ∀ x : Store, x 31 = ((j+1:ℕ):ℤ) → x 26 = (R.C:ℤ) →
      ∀ e < L.N, ticket e ∈ ys → y (ticket e) = lookup (req i) (item j) →
      Apply (outer (PAt P i) R x) used (cursor 32) act D L.C L.N e d₃ δ
        (effect (req i) (item j) (ticket e)))
    (v : V) (fit : Fits D.limit m) (live : P v m) (h18 : m 18 = N)
    (budget : used v + δ * (qs.toList.map
      (fun a => tally xs c f (k a) ys l y (lookup a))).sum ≤ D.limit) :
    Achieves D (fullPass right left act) m
      (fullTime R L d₁ d₂ d₃ qs.card
        (qs.toList.map (fun a => (Radix.search c xs f (k a)).items.length)).sum
        (qs.toList.map (fun a => tally xs c f (k a) ys l y (lookup a))).sum)
      fun n => P (v+(qs.toList.map
        (fun a => totalFor xs c f (k a) ys l y (lookup a) (effect a))).sum) n ∧
        n 18 = 0 ∧ Fits D.limit n := by
  let fee (a : Q) := (Radix.search c xs f (k a)).items.length
  let wl (a : Q) := tally xs c f (k a) ys l y (lookup a)
  let F (a : Q) := totalFor xs c f (k a) ys l y (lookup a) (effect a)
  have eq {V : Type} [AddCommMonoid V] (a : Q → V) :
      ((List.range N).map (fun i => a (req i))).sum = (qs.toList.map a).sum := by
    simpa only [List.map_map,Function.comp_def] using (ord.map a).sum_eq
  have hn : N = qs.card := by simpa using ord.length_eq
  change used v + δ * (qs.toList.map wl).sum ≤ D.limit at budget
  rw [←eq,←List.sum_map_mul_left] at budget
  have h := sweep_run P used (turn right left act)
    (fun i => d₁+eachCost R L d₂ d₃ (fee (req i)) (wl (req i))+1)
    (fun i => δ * wl (req i)) (fun i => F (req i)) hw steadyP
    (fun i _ => debit_total used _ _ _ _ _ _ _ _ _ _ (consume (req i)))
    (fun i hi => turn_run P used hr hl here tab ts (k (req i)) (lookup (req i))
      right left act d₁ d₂ d₃ δ (effect (req i)) stableR stableL
      (consume (req i)) (first i hi) (prep i hi) (step i hi))
    v fit live budget h18
  rw [fullTime_exact,eq fee,eq wl,eq F,hn] at h
  exact h

end Word3.Probe.Link
