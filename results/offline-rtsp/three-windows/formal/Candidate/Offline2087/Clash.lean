import Candidate.Offline2087.Survivor
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment

variable {V : Type} {i : Instance V} {s t s' t' : State V} {m n : Move V} {e f : Edge V}

theorem bought_more (m : Move V) (s : State V) : s.bought ⊆ (m.apply s).bought := by
  intro e h;change e ∈ m.bought s
  unfold Move.bought;split
  · exact h
  · exact .tail _ h

theorem Missing.before (p : Missing i (m.apply s) e) (h : m.dt=0) : Missing i s e := by
  have u := p.1
  rw [Move.update,h,Rat.zero_mul,Rat.zero_add] at u
  exact ⟨u,fun t => p.2 (bought_more m s t)⟩

def Aware (i : Instance V) (s t : State V) :=
  ∀ e f, Missing i s e → Missing i t f → e≠f → Safe i s e
structure Linked (i : Instance V) (s t : State V) : Prop where
  aligned : Sync i.vs s t
  first : Aware i s t
  second : Aware i t s

theorem Linked.reverse (a : Linked i s t) : Linked i t s := ⟨a.aligned.symm,a.second,a.first⟩

theorem Linked.pause (a : Linked i s t) (h : i.Input) (u : i.Accurate s)
    (leg : m.Legal s i) (z : m.dt=0) : Linked i (m.apply s) t :=
  ⟨a.aligned.still z,fun _ _ p q n => Safe.zero h u leg z (a.first _ _ (p.before z) q n),
    fun _ _ p q n => a.second _ _ p (q.before z) n⟩

variable [DecidableEq V] {b : Scene V} {β : Rat}

omit [DecidableEq V] in
theorem Node.cost_eq (u : Node b β s) (w : Sync b.vs s t) (h : e ∈ s.bought) :
    Quota.load t.dual e=b.test.c e := (w.load _).symm.trans (u.ok.tight _ h)

theorem clash_free (h : b.Ready) (r : Node b β s) (u : Node b β t)
    (e₀ : Missing (b.atPrice β) s e) (f₀ : Missing (b.atPrice β) t f)
    (ne : e≠f) : f ∈ s.bought := by
  by_cases q : f ∈ s.bought
  · exact q
  exact False.elim (Test.disjoint_conflicts (h.member e) (h.member f) (r.clash _ e₀)
    (u.clash _ f₀) (by simp [q,Ne.symm ne]))

theorem Node.unique (h : b.Ready) (r : Node b β s)
    (e₀ : Missing (b.atPrice β) s e) (f₀ : Missing (b.atPrice β) s f) : e=f := by
  by_cases q : e=f
  · exact q
  exact False.elim (f₀.2 (clash_free h r r e₀ f₀ q))

theorem fresh_cover (h : b.Ready) (p : 0 ≤ β) (u : Linked (b.atPrice β) s t)
    (l : Node b β s) (r : Node b β t)
    (l' : Node b β (m.apply s)) (r' : Node b β (n.apply t))
    (leg : Tick b β s m) (step : 0 < m.dt) :
    Aware (b.atPrice β) (m.apply s) (n.apply t) := by
  intro e f x y ne
  have not0 : e ∉ s.bought := fun k => x.2 (bought_more _ _ k)
  have not1 : f ∉ t.bought := fun k => y.2 (bought_more _ _ k)
  by_cases old : Quota.load s.dual e = b.test.c e
  · have m₀ : Missing (b.atPrice β) s e := ⟨old,not0⟩
    have pre : f ∈ s.bought := clash_free h l r' m₀ y ne
    have pre' : Missing (b.atPrice β) t f := ⟨l.cost_eq u.aligned pre,not1⟩
    have spent := Safe.internal l.ok leg.legal step (u.first _ _ m₀ pre' ne) m₀
    exact .inl (fun k => spent (old_open e k))
  · have no : f ∉ s.bought := by
      intro m₀
      have d : Missing (b.atPrice β) t f := ⟨l.cost_eq u.aligned m₀,not1⟩
      exact old (r.cost_eq u.aligned.symm (clash_free h r l' d x (Ne.symm ne)))
    have payment : 0<m.rate s e := by
      have q := x.1
      rw [Move.update] at q
      change _ = b.test.c e at q
      rcases rate_options l.ok.parts.parts m e with a|a|a
      · rw [a,Rat.mul_zero,Rat.zero_add] at q;contradiction
      · rw [a];decide +kernel
      · rw [a];decide +kernel
    obtain ⟨C,d,w⟩ := speed_open (a:=m.active s) (fun _ z => z) payment
    have alive : C b.root=false → m.dt < (b.atPrice β).bank s C := by
      intro a
      have le := leg.legal.room C d a
      by_cases eq : m.dt=(b.atPrice β).bank s C
      · exact False.elim (Test.disjoint_conflicts (h.member e) (h.member f)
          (leg.shock C d a eq e x) (r'.clash f y) (by simp [no,Ne.symm ne]))
      · grind
    have live := fun v (k : C v=true) => stays_awake (h.data p) l.ok leg.legal d k alive
    unfold crosses at w
    by_cases r : C e.1=true
    · exact .inr (.inl (live _ r))
    · exact .inr (.inr (live e.2 (by grind)))

theorem Linked.tick (h : b.Ready) (p : 0 ≤ β) (u : Linked (b.atPrice β) s t)
    (l : Node b β s) (r : Node b β t)
    (l' : Node b β (m.apply s)) (r' : Node b β (n.apply t))
    (a : Tick b β s m) (d : 0<m.dt) (w : Tick b β t n) (q : 0<n.dt) :
    Linked (b.atPrice β) (m.apply s) (n.apply t) := by
  have align := active_pair (h.data p) u.aligned l.ok r.ok a.legal d w.legal q
  have eq : m.dt=n.dt := Rat.le_antisymm (duration_le u.aligned a.legal w.legal q align)
    (duration_le u.aligned.symm w.legal a.legal d align.symm)
  exact ⟨u.aligned.advance eq align,fresh_cover h p u l r l' r' a d,
    fresh_cover h p u.reverse r l r' l' w q⟩

end Offline2087.Growth
