import Candidate.Offline2087.Replay

/-! The traces to be compared need not carry affine expressions.
Keep only the two consequences of genericity needed in D.6: a tight
unbought link yields a short relation supported on itself and purchased
links, and a simultaneous exhaustion gives the relation even before
adding the chosen link. -/
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type} [DecidableEq V]

def Missing (i : Instance V) (s : State V) (e : Edge V) :=
  Quota.load s.dual e=i.c e ∧ e ∉ s.bought

structure Node (b : Scene V) (β : Rat) (s : State V) : Prop where
  ok : (b.atPrice β).Accurate s
  clash : ∀ e, Missing (b.atPrice β) s e → b.test.Collision β (e::s.bought) e

structure Tick (b : Scene V) (β : Rat) (s : State V) (m : Move V) : Prop where
  legal : m.Legal s (b.atPrice β)
  shock : ∀ C ∈ m.active s, C b.root=false → m.dt=(b.atPrice β).bank s C →
    ∀ e, Missing (b.atPrice β) (m.apply s) e → b.test.Collision β (e::s.bought) e

inductive Chain (b : Scene V) (β : Rat) (z : State V) : Nat → State V → Prop where
  | stop (good : Node b β z) (done : Instance.finished z) : Chain b β z 0 z
  | cons {n : Nat} {s : State V} {m : Move V} (good : Node b β s) (step : Tick b β s m)
      (rest : Chain b β z n (m.apply s)) : Chain b β z (n+1) s

variable {b : Scene V} {α β δ : Rat} {s t v z : State V} {k n : Nat}

theorem Parallel.node (p : Parallel b α β s t k) (a : b.Ready) (n : k≤b.steps) :
    Node b β t := by
  refine ⟨p.replay,?_⟩
  rintro e ⟨h,m⟩
  have u := p.loads e
  change Quota.load t.dual e=b.test.c e at h
  rw [h] at u
  rw [p.bought] at m ⊢
  exact Test.fresh a.simple (a.member e) m u (by have := a.fits n;have := b.scale_le k;omega)

omit [DecidableEq V] in
theorem rate_options (h : Partition s.groups) (m : Move V) (e : Edge V) :
    m.rate s e=0 ∨ m.rate s e=1 ∨ m.rate s e=2 := by
  by_cases p : 0 < m.rate s e
  · exact .inr (one_or_two h List.filter_sublist p)
  · have t : 0 ≤ m.rate s e := speed_nn ..
    exact .inl (by grind)

theorem tick (a : Scope b α β k) (p : Parallel b α β s t k) (w : Forecast b α β s t k δ) :
    Tick b β t (replay (b.atPrice α) s δ) := by
  let m := replay (b.atPrice α) s δ
  have l := legal_forecast a p w
  refine ⟨l,?_⟩
  intro C q r eq e u
  have h : C ∈ t.groups := (List.mem_filter.mp q).1
  rw [p.groups] at h
  have time := p.funds C h r
  have lo := p.loads e
  have candidate := (time.mulCount (rate_options p.replay.parts.parts m e)).add lo
  have pay : (b.atPrice β).bank t C * m.rate t e + Quota.load t.dual e = b.test.c e := by
    rw [←eq];exact (m.update t e).symm.trans u.1
  rw [pay] at candidate
  have empty : e ∉ t.bought := by
    intro v
    apply u.2
    change e ∈ m.bought t
    unfold Move.bought;split
    · exact v
    · exact .tail _ v
  rw [p.bought] at empty ⊢
  exact Test.fresh a.input.simple (a.input.member e) empty candidate
    (by have := a.fits;have := b.scale_le k;omega)

theorem project (a : b.Ready) (p : 0 ≤ α) (q : 0 ≤ β) (h : Gap b.test.height α β)
    (f : Parallel b α β s t k) {n : Nat} (r : k+n=b.steps)
    (terminal : Instance.finished (Bit.repeatN (b.atPrice α).step s n)) :
    ∃ z, Chain b β z n t ∧ z.read = (Bit.repeatN (b.atPrice α).step s n).read := by
  induction n generalizing k s t with
  | zero =>
    have finished : Instance.finished s := terminal
    have done : Instance.finished t := by unfold Instance.finished;rw [f.groups];exact finished
    have e : t.read=s.read := by unfold State.read;rw [f.stops,f.bought]
    exact ⟨t,.stop (f.node a (by omega)) done,e⟩
  | succ n ih =>
    let i := b.atPrice α
    obtain ⟨δ,u⟩ := forecast a f
    have w : Scope b α β k := ⟨a,p,q,h,a.fits (by omega)⟩
    rw [Bit.repeat_succ] at terminal
    obtain ⟨z,k₀,k₁⟩ := ih (advance w f u) (by omega) terminal
    rw [Bit.repeat_succ]
    exact ⟨z,.cons (f.node a (by omega)) (tick w f u) k₀,k₁⟩

theorem chamber (a : b.Ready) (p : 0≤α) (q : 0≤β) (h : Gap b.test.height α β) :
    ∃ z, Chain b β z b.steps (empty b.vs) ∧ z.read=(b.atPrice α).run.read :=
  project a p q h (begin_run a p q) (Nat.zero_add b.steps) (Instance.done (a.data p)).2

end Offline2087.Growth
