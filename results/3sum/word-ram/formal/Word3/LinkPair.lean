import Word3.LinkEmit

/-! One physical outer probe, with one inner probe per compatible right
record and one action for every returned ticket. Both list lengths in
the price formula refer to the actual original-index groups. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {R L : Spec} {A K E H Q : Type} {xs : Finset A} {c : Codec K}
  {f : A → K} {item : ℕ → A} [DecidableEq K]
  {ys : Finset E} {l : Codec H} {y : E → H} {ticket : ℕ → E} [DecidableEq H]

variable {V : Type} [AddCommMonoid V] (P : V → Store → Prop) (used : V → ℕ)

def both (left act : Code) := enumerate 24 (visit left act)

def eachCost (R L : Spec) (fee per nRight nLeft : ℕ) :=
  inspectTime R.d + 4 + (fee+inspectTime L.d+210)*nRight + (per+205)*nLeft

theorem cost_pair (R L : Spec) (fee per : ℕ) (u : List A) (v : A → List E) :
    priced R.d u (fun a => fee + priced L.d (v a) (fun _ => per) + 1) =
      eachCost R L fee per u.length (u.map (fun a => (v a).length)).sum := by
  induction u with
  | nil => simp [priced,eachCost]
  | cons x u ih =>
    unfold priced eachCost at ih ⊢
    simp only [List.length_cons,List.map_cons,List.sum_cons,map_sum_const] at ih ⊢
    linear_combination ih

noncomputable def totalFor (xs : Finset A) (c : Codec K) (f : A → K) (k : K)
    (ys : Finset E) (l : Codec H) (y : E → H) (lookup : A → H) (effect : A → E → V) :=
  ((Radix.search c xs f k).items.map fun a =>
    ((Radix.search l ys y (lookup a)).items.map (effect a)).sum).sum

theorem group_len (l : Codec H) (ys : Finset E) (y : E → H) (v : H) :
    (Radix.search l ys y v).items.length = (Radix.search l ys y v).count := by
  classical
  rw [←List.toFinset_card_of_nodup (Radix.search_nodup l ys y v),Radix.search_set,Radix.search_count]

omit [DecidableEq K] in
theorem total_for_const (xs : Finset A) (c : Codec K) (f : A → K) (k : K)
    (ys : Finset E) (l : Codec H) (y : E → H) (lookup : A → H) (δ : ℕ) :
    totalFor xs c f k ys l y lookup (fun _ _ => δ) = δ * tally xs c f k ys l y lookup := by
  unfold totalFor tally
  simp only [map_sum_const,group_len,←List.sum_map_mul_left]

theorem both_run (h : Opened R D t m) (fit : Fits D.limit m) (hr : R.a=24) (hl : L.a=32)
    (here : 40 ≤ R.C) (tab : Rows R xs c f item) (ts : Rows L ys l y ticket)
    (k : K) (key : m 30 = (c.value k:ℤ)) (lookup : A → H)
    (left act : Code) (fee per δ : ℕ) (effect : A → E → V)
    (stableR : Calm P 24) (stableL : Calm P 32)
    (consume : ∀ a e v, used (v+effect a e) ≤ used v + δ)
    (prep : ∀ i < R.N, item i ∈ xs → f (item i)=k → ∀ v,
      KeyFor (P v) D R L left fee i (l.value (lookup (item i))))
    (step : ∀ i < R.N, item i ∈ xs → f (item i)=k →
      ∀ x : Store, x 31 = ((i+1:ℕ):ℤ) → x 26 = (R.C:ℤ) →
      ∀ j < L.N, ticket j ∈ ys → y (ticket j) = lookup (item i) →
      Apply (outer P R x) used (cursor 32) act D L.C L.N j per δ (effect (item i) (ticket j)))
    (v : V) (live : P v m)
    (room : used v + δ * tally xs c f k ys l y lookup ≤ D.limit) :
    Achieves D (both left act) m
      (eachCost R L fee per (Radix.search c xs f k).items.length (tally xs c f k ys l y lookup))
      fun n => P (v + totalFor xs c f k ys l y lookup effect) n ∧
        n 31 = 0 ∧ Fits D.limit n := by
  let rows := fun a => (Radix.search l ys y (lookup a)).items
  let pay := fun a => fee+priced L.d (rows a) (fun _ => per)+1
  let debit := fun a => ((rows a).map (fun _ => δ)).sum
  let ef := fun a => ((rows a).map (effect a)).sum
  have step' (i : ℕ) (hi : i < R.N) (h1 : item i ∈ xs) (h2 : f (item i)=k) :
      Apply P used (cursor R.a) (visit left act) D R.C R.N i
        (pay (item i)) (debit (item i)) (ef (item i)) := by
    rw [hr]
    exact visit_step P used stableL here hl ts (lookup (item i)) left act fee
      (prep i hi h1 h2) (fun _ => per) (fun _ => δ) (effect (item i))
      (fun e _ _ => consume _ e) (step i hi h1 h2)
  have cm (a : A) (_ : a ∈ xs) (_ : f a = k) (v : V) :
      used (v + ef a) ≤ used v + debit a :=
    sum_used used (rows a) (fun _ => δ) (effect a) (fun e _ => consume _ e) v
  have hkey : m (R.a+6) = (c.value k:ℤ) := by rw [hr];exact key
  have stable : ∀ v, Stable R.a (P v) := by rw [hr];exact stableR
  rw [←total_for_const] at room
  have hu := gather P used (visit left act) h fit tab k hkey stable pay debit ef cm step' v live room
  have ht : ((Radix.search c xs f k).items.map (fun a => (rows a).length)).sum =
      tally xs c f k ys l y lookup := by simp only [rows,group_len,tally]
  unfold pay at hu
  rw [hr,cost_pair,ht] at hu
  exact hu

end Word3.Probe.Link
