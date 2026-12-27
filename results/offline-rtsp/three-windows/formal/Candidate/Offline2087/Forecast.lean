import Candidate.Offline2087.Balances

namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type}

def replay (i : Instance V) (s : State V) (δ : Rat) : Move V :=
  ⟨i.burning s,(i.winner s).1,δ⟩

theorem actual (i : Instance V) (s : State V) : (replay i s (i.dt s)).apply s=i.step s :=
  Move.ordinary_state i s

theorem replayEdge (i : Instance V) (s : State V) {e : Edge V} (p : (i.winner s).1=some e) :
    e ∈ (i.step s).bought := by unfold Instance.step;dsimp only;rw [p];exact .head _

theorem replay_vertices (i : Instance V) {s t : State V} (δ : Rat)
    (q : t.groups=s.groups) :
    (replay i s δ).active t = i.active s ∧ (replay i s δ).off t=i.inactive s ∧
      (replay i s δ).groups t=(i.step s).groups := by
  unfold Move.active Move.off Move.groups
  rw [q];refine ⟨rfl,rfl,?_⟩
  unfold replay Instance.step;dsimp only;cases (i.winner s).1 <;> rfl

theorem replay_rate (i : Instance V) {s t : State V} (δ : Rat) (q : t.groups=s.groups) (e) :
    (replay i s δ).rate t e=i.rate s e := by rw [Move.rate,(replay_vertices _ δ q).1];rfl

structure Forecast (b : Scene V) (α β : Rat) (s t : State V) (k : Nat) (δ : Rat) : Prop where
  times : b.test.Twin α β ((b.atPrice α).step s).bought
    (k+1) (4*b.span k) ((b.atPrice α).dt s) δ
  tight : ∀ e, ((b.atPrice α).winner s).1=some e →
    0 < (b.atPrice α).rate s e ∧ δ*(b.atPrice α).rate s e + Quota.load t.dual e=b.test.c e
  expires : ((b.atPrice α).winner s).1=none → 0 < δ →
    ∃ C ∈ (b.atPrice α).active s, C b.root=false ∧ δ=(b.atPrice β).bank t C

variable {b : Scene V} {α β δ : Rat} {s t : State V} {k : Nat}

theorem earned {T : Test (Edge V)} {x : Edge V} {S : Graph V} [DecidableEq V]
    (nd : T.l.Nodup) (m : x ∈ T.l) (h : x ∈ S) (k : Nat) :
    T.Twin α β S k (2^k) (T.c x) (T.c x) :=
  Test.of_rep (Rep.price nd m h k T.c)

theorem forecast [DecidableEq V] (u : b.Ready) (p : Parallel b α β s t k) :
    ∃ δ, Forecast b α β s t k δ := by
  let i := b.atPrice α
  let j := b.atPrice β
  have w := i.subsequence s
  rcases Instance.winner_event i s with ⟨e,h,q,f⟩ | ⟨q,rest⟩
  · let r := (j.c e-Quota.load t.dual e)/i.rate s e
    have m := replayEdge i s q
    have c := earned (α:=α) (β:=β) u.simple (u.member e) m k
    have l := (p.loads e).widen w (Nat.le_refl _)
    have speed : i.rate s e=1 ∨ i.rate s e=2 :=
      one_or_two p.run.parts.parts List.filter_sublist h
    have wait := (c.sub l).quotient speed
    have dur : b.test.Twin α β (i.step s).bought (k+1) (4*b.span k) (i.dt s) r := by
      rw [f]
      exact wait.relax (by have := b.scale_le k;omega)
    refine ⟨r,dur,?_,?_⟩
    · intro f m
      change (i.winner s).1=some f at m
      have a := Option.some.inj (m.symm.trans q)
      subst f;refine ⟨h,?_⟩
      change r*i.rate s e+Quota.load t.dual e=j.c e
      unfold r
      rw [Rat.div_mul_cancel (Rat.ne_of_gt h)];grind
    · intro m;exact False.elim (by change (i.winner s).1=none at m;rw [q] at m;contradiction)
  · rcases rest with ⟨_,f⟩|⟨C,m,h,f⟩
    · refine ⟨0,?_,?_,?_⟩
      · change b.test.Twin _ _ _ _ _ (i.dt s) _
        rw [f];exact Test.Twin.zero ..
      · intro e m;change (i.winner s).1=some e at m;rw [q] at m;contradiction
      · intro _ t;grind
    · have a := (p.funds C (List.mem_filter.mp m).1 h).next
      refine ⟨j.bank t C,?_,?_,fun _ _ => ⟨C,m,h,rfl⟩⟩
      · change b.test.Twin _ _ _ _ _ (i.dt s) _
        rw [f];exact a.widen w (by omega)
      · intro e v;change (i.winner s).1=some e at v;rw [q] at v;contradiction

theorem forecast_load (p : Parallel b α β s t k) (w : Forecast b α β s t k δ) (e : Edge V) :
    let i := b.atPrice α
    b.test.Twin α β (i.step s).bought (k+1) (10*b.span k)
      (Quota.load (i.step s).dual e) (Quota.load ((replay i s δ).apply t).dual e) := by
  let i := b.atPrice α
  have range : i.rate s e=0 ∨ i.rate s e=1 ∨ i.rate s e=2 := by
    by_cases l : 0 < i.rate s e
    · exact .inr (one_or_two p.run.parts.parts List.filter_sublist l)
    · have n : 0 ≤ i.rate s e := speed_nn ..
      exact .inl (by grind)
  have l₀ := (p.loads e).next.widen (i.subsequence s) (Nat.le_refl _)
  have q := (w.times.mulCount range).add l₀
  dsimp only
  rw [Instance.new_load,Move.update,replay_rate _ _ p.groups]
  exact q.relax (by omega)

end Offline2087.Growth
