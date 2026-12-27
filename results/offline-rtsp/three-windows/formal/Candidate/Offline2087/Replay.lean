import Candidate.Offline2087.Forecast
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type} [DecidableEq V] {b : Scene V} {α β δ : Rat} {s t : State V} {k : Nat}

structure Scope (b : Scene V) (α β : Rat) (k : Nat) : Prop where
  input : b.Ready
  first : 0 ≤ α
  second : 0 ≤ β
  gap : Gap b.test.height α β
  fits : 16*b.span k ≤ b.test.B

theorem legal_forecast (a : Scope b α β k) (p : Parallel b α β s t k)
    (w : Forecast b α β s t k δ) :
    (replay (b.atPrice α) s δ).Legal t (b.atPrice β) := by
  let i := b.atPrice α
  let j := b.atPrice β
  let z := replay i s δ
  obtain ⟨x,y,_⟩ := replay_vertices i δ p.groups
  have fit := a.fits
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (Test.Twin.zero _ _ _ _ _ 0).le w.times a.gap (by omega) (Instance.duration p.run)
  · intro C m
    rw [y] at m
    have k₀ := Instance.sleep_now p.run m
    have bank := p.funds C (List.mem_filter.mp m).1 k₀.1
    have l : i.bank s C ≤ 0 := by
      unfold Instance.bank
      rw [k₀.2];grind
    have q : j.bank t C ≤ 0 := bank.le_zero a.gap (by omega) l
    have h := p.replay.dual.localBound C k₀.1
    refine ⟨k₀.1,?_⟩
    change (b.atPrice β).bank t C ≤ 0 at q
    unfold Instance.bank at q;grind
  · intro C m n
    rw [x] at m
    have l := p.funds C (List.mem_filter.mp m).1 n
    exact w.times.le (l.next.widen (i.subsequence s) (Nat.le_refl _)) a.gap (by omega)
      (Instance.next_sleep m n)
  · intro e
    let B := e::(i.step s).bought
    have q := (forecast_load p w e).widen (H:=B) (fun _ m => .tail _ m) (Nat.le_refl _)
    have cost := earned (α:=α) (β:=β) (S:=B) a.input.simple (a.input.member e) (.head _) (k+1)
    rw [←Move.update]
    exact q.le cost a.gap (by rw [Nat.pow_succ];have := b.scale_le k;omega)
      (Instance.price_safe (a.input.data a.first) p.run e)
  · intro e m
    rw [replay_rate _ _ p.groups]
    exact w.tight _ m
  · intro m h
    rw [x]
    exact w.expires m h

theorem one_balance (a : Scope b α β k) (p : Parallel b α β s t k)
    (w : Forecast b α β s t k δ) {C : Side V} (m : C ∈ s.groups) (n : C b.root=false) :
    let i := b.atPrice α
    let j := b.atPrice β
    let next := (replay i s δ).apply t
    b.test.Twin α β (i.step s).bought (k+1) (6*b.span k)
      (i.bank (i.step s) C) (j.bank next C) := by
  let i := b.atPrice α
  let j := b.atPrice β
  have eq := Move.bank (Move.ordinary (a.input.data a.first) p.run) (a.input.data a.first) p.run m
  rw [Move.ordinary_state] at eq
  have u := Move.bank (legal_forecast a p w) (a.input.data a.second) p.replay
    (C:=C) (by rw [p.groups];exact m)
  have pair := (p.funds C m n).next.widen (i.subsequence s) (Nat.le_refl _)
  dsimp only
  rw [eq,u]
  have vary (f : Bool) :
      b.test.Twin α β (i.step s).bought (k+1) (6*b.span k)
        (i.bank s C-(if f then i.dt s else 0)) (j.bank t C-(if f then δ else 0)) := by
    cases f with
    | true => exact (pair.sub w.times).relax (k:=6*b.span k) (by omega)
    | false =>
      have z (x : Rat) : x-0=x := by grind
      simp only [Bool.false_eq_true,ite_false,z]
      exact pair.relax (k:=6*b.span k) (by omega)
  exact vary (i.burning s C)

theorem next_balance (a : Scope b α β k) (p : Parallel b α β s t k)
    (w : Forecast b α β s t k δ) {C : Side V} (m : C ∈ ((b.atPrice α).step s).groups)
    (n : C b.root=false) :
    let i := b.atPrice α
    let j := b.atPrice β
    let next := (replay i s δ).apply t
    b.test.Twin α β (i.step s).bought (k+1) (b.span (k+1))
      (i.bank (i.step s) C) (j.bank next C) := by
  let i := b.atPrice α
  let j := b.atPrice β
  let N := (replay i s δ).apply t
  have e : (i.step s).groups =
    match (i.winner s).1 with
    | none => s.groups
    | some e => fuse s.groups e := by unfold Instance.step;dsimp only;cases (i.winner s).1 <;> rfl
  change C ∈ (i.step s).groups at m
  rw [e] at m
  cases q : (i.winner s).1 with
  | none =>
    rw [q] at m
    exact (one_balance a p w m n).relax (by rw [b.next];omega)
  | some e =>
    obtain ⟨X,Y,l,h⟩ := p.run.parts.parts.split (Instance.buy q).1
    rw [q] at m
    change C ∈ fuse s.groups e at m
    rw [h.next] at m
    rcases List.mem_cons.mp m with eq|u
    · subst C
      have xn : X b.root=false := by unfold join at n;grind
      have yn : Y b.root=false := by unfold join at n;grind
      have A := one_balance a p w h.pair.1 xn
      have B := one_balance a p w h.pair.2 yn
      have sep := h.separate p.run.parts.parts
      have l₁ : compatible (i.step s).dual X :=
        (Instance.growth_budget (a.input.data a.first) p.run).2.1 X h.pair.1
      have l₂ : compatible N.dual X :=
        ((legal_forecast a p w).stepBudget (a.input.data a.second) p.replay).2.1 X
          (by rw [p.groups];exact h.pair.1)
      change b.test.Twin _ _ _ _ _ (i.bank (i.step s) _) (j.bank N _)
      rw [merge_balance (i:=i) a.input.full l₁ sep,merge_balance (i:=j) a.input.full l₂ sep]
      exact (A.add B).relax (by rw [b.next];omega)
    · exact (one_balance a p w (h.old_member u) n).relax (by rw [b.next];omega)

theorem advance (a : Scope b α β k) (p : Parallel b α β s t k) (w : Forecast b α β s t k δ) :
    let i := b.atPrice α
    Parallel b α β (i.step s) ((replay i s δ).apply t) (k+1) := by
  let i := b.atPrice α
  have u := replay_vertices i δ p.groups
  refine ⟨u.2.2,?_,?_,Instance.round (a.input.data a.first) p.run,
    (legal_forecast a p w).preserve (a.input.data a.second) p.replay,
    fun e => (forecast_load p w e).relax (by rw [b.next];omega),
    fun _ m h => next_balance a p w m h⟩
  · change (replay i s δ).bought t=(i.step s).bought
    unfold Move.bought replay Instance.step
    dsimp only;rw [p.bought];cases (i.winner s).1 <;> rfl
  · change (replay i s δ).off t++t.asleep=(i.step s).asleep
    rw [u.2.1,p.stops,Instance.step_sleep]

end Offline2087.Growth
