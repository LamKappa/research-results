import Candidate.Offline2087.Align
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type} [DecidableEq V] {b : Scene V} {β : Rat}
    {s t z w : State V} {m n : Move V} {i j : Nat}

def Reached (b : Scene V) (s z w : State V) :=
  Sync b.vs z w ∧ ∀ x ∈ z.log, 0<x.dt →
    x ∈ s.log ∨ SplitLayer (o:=b.root) b.vs z.read w.read x

theorem Reached.discard (r : Reached b (m.apply s) z w) (q : m.dt=0) :
    Reached b s z w := by
  refine ⟨r.1,fun x a k => ?_⟩
  rcases r.2 x a k with v|v
  · rcases List.mem_cons.mp v with e|p
    · change x=m.piece s at e
      rw [e] at k;change 0<m.dt at k;grind
    · exact .inl p
  · exact .inr v

theorem sync_steps (ready : b.Ready) (pos : 0≤β) (e : Linked (b.atPrice β) s t)
    (a : Chain b β z i s) (d : Chain b β w j t) (N : Nat) (lim : i+j≤N) :
    Reached b s z w := by
  induction N generalizing i j s t with
  | zero =>
    have ai : i=0 := by omega
    have di : j=0 := by omega
    subst i;subst j
    cases a;cases d
    exact ⟨e.aligned,fun _ p _ => .inl p⟩
  | succ N ih =>
    cases a with
    | stop h f =>
      cases d with
      | stop => exact ⟨e.aligned,fun _ x _ => .inl x⟩
      | cons u v k =>
        have p := no_later e.aligned.symm u.ok h.ok f v.legal
        exact ih (e.reverse.pause (ready.data pos) u.ok v.legal p).reverse
          (.stop h f) k (by omega)
    | @cons i s m h f u =>
      by_cases k : m.dt=0
      · exact (ih (e.pause (ready.data pos) h.ok f.legal k) u d (by omega)).discard k
      have p : 0<m.dt := by have := f.legal.duration;grind
      cases d with
      | stop g q => exact False.elim (k (no_later e.aligned h.ok g.ok q f.legal))
      | @cons j t n r g v =>
        by_cases q : n.dt=0
        · exact ih (e.reverse.pause (ready.data pos) r.ok g.legal q).reverse
            (.cons h f u) v (by omega)
        have l : 0<n.dt := by have := g.legal.duration;grind
        have joint := Linked.tick ready pos e h r u.head v.head f p g l
        have out := ih joint u v (by omega)
        refine ⟨out.1,fun x a k => ?_⟩
        rcases out.2 x a k with y|y
        · rcases List.mem_cons.mp y with x₀|x₀
          · rw [x₀]
            exact .inr (aligned_layer ready pos e h r f p g l u v out.1)
          · exact .inl x₀
        · exact .inr y

theorem beginning (b : Scene V) (β : Rat) (fee : ∀ e, 0<b.test.c e) :
    Linked (b.atPrice β) (empty b.vs) (empty b.vs) := by
  have none (e : Edge V) : ¬ Missing (b.atPrice β) (empty b.vs) e := by
    intro h
    have h₀ : (0:Rat) = b.test.c e := h.1
    have := fee e;grind
  exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,fun _ _ a _ _ => False.elim (none _ a),
    fun _ _ a _ _ => False.elim (none _ a)⟩

theorem exact_pair (ready : b.Ready) (pos : 0≤β)
    (a : Chain b β z i (empty b.vs)) (d : Chain b β w j (empty b.vs))
    (fee : ∀ e, 0<b.test.c e)
    {D : Rat} (bounded : ∀ e, b.test.c e ≤ D) :
    Neighbor b.vs b.root b.reward z.read w.read z.log b.test.c β ∧
      homeAmount b.root z.dual ≤ D ∧ ∀ e, Quota.load z.dual e ≤ b.test.c e := by
  have link := sync_steps ready pos (beginning b β fee) a d (i+j) (Nat.le_refl _)
  have size : 0 ≤ D := Rat.le_trans (ready.fees _) (bounded (b.root,b.root))
  obtain ⟨bound,nn⟩ := a.transfer ready pos bounded size (fun _ m => False.elim (by contradiction))
  have u := d.limit
  have v : Limit b.vs b.root b.reward z.dual b.test.c β w.read := by
    refine ⟨u.toSpanning,fun e m => (link.1.load e).trans (u.tight e m),?_⟩
    intro C m
    exact ⟨(u.closed C m).1,(link.1.debt _).trans (u.closed C m).2⟩
  refine ⟨⟨a.endNode.1.ok.dual,a.limit,v,nn,?_⟩,bound,a.endNode.1.ok.budget⟩
  intro x m p
  exact (link.2 x m p).resolve_left (by simp [empty])

theorem adjacent_runs (ready : b.Ready) (fee : ∀ e, 0<b.test.c e)
    {D α γ : Rat} (bounded : ∀ e, b.test.c e ≤ D) (positive : 0<α) (later : α<γ)
    (lo : ¬SmallPoint b.test.height α) (hi : ¬SmallPoint b.test.height γ)
    (unique : ∀ u v, SmallPoint b.test.height u → SmallPoint b.test.height v →
      α ≤ u ∧ u ≤ γ → α ≤ v ∧ v ≤ γ → u=v) :
    ∃ lam l, Neighbor b.vs b.root b.reward (b.atPrice α).run.read (b.atPrice γ).run.read
      l b.test.c lam ∧ homeAmount b.root (history l) ≤ D ∧
      ∀ e, Quota.load (history l) e ≤ b.test.c e := by
  obtain ⟨v,p,_,u,w⟩ := shared_limit later lo hi unique
  have n : 0 ≤ v := by grind
  obtain ⟨x,a,d⟩ := chamber ready (Rat.le_of_lt positive) n u
  obtain ⟨y,c,f⟩ := chamber ready (by grind) n w
  rw [←d,←f]
  exact ⟨v,x.log,exact_pair ready n a c fee bounded⟩

end Offline2087.Growth
