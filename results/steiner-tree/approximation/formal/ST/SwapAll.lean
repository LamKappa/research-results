import ST.MapLinks
/-! Transport a complete simultaneous response back to the independent
purchase templates, retaining their original physical placement. -/
namespace ST
open KSum Physical Deal

namespace Problem
variable {Q V E : Type} [DecidableEq Q] [DecidableEq V]

noncomputable def prices (g : Problem V E) (x : Item Q) (f : Q → V) :=
  fun i => (g.costs x f i:ℝ)

noncomputable def due (g : Problem V E) (x : Item Q) (f : Q → V) :=
  bid x.sheet x.current x.group (g.prices x f)

def Repriced (g : Problem V E) (x : Item Q) (f : Q → V) (F : Finset Q) (y : Item Q) :=
  (F=x.current.used → y=x) ∧ y.OK ∧
  y.ports=x.ports ∧ y.physical=x.physical ∧ y.sheet=x.sheet ∧
  (∑ i∈x.current.used \ F, g.due x f i) + (y.rating (g.costs y f) : ℝ) ≤
    (x.rating (g.costs x f):ℝ)

omit [DecidableEq Q] in
theorem price_eq {x y : Item Q} (g : Problem V E) (f : Q → V) (h : x.physical = y.physical) :
    g.costs x f = g.costs y f := by funext;rw [costs,costs,row,row,h]

theorem changed {g : Problem V E} {x : Item Q} {f : Q → V} {F : Finset Q}
    {y : LiveSet Q Q} {o : Q → Outcome} (h : x.OK)
    (r : Reply x.current y F x.group o)
    (p : (∑ i ∈ x.current.used \ F, g.due x f i) +
        potential x.sheet y (x.group.next (x.current.used \ F)) (g.prices x f) ≤
        potential x.sheet x.current x.group (g.prices x f)) :
    g.Repriced x f F (x.update F y) := by
  refine ⟨?_,Reply.ok (x:=x) h r,rfl,rfl,rfl,?_⟩
  · intro e;subst F;exact Reply.untouched_all r
  rw [Item.rating_cast,Item.rating_cast]
  exact p
end Problem

namespace Rack
variable {A Q V E : Type} [DecidableEq A] [DecidableEq Q] [DecidableEq V] [DecidableEq E]
    [Fintype A] [Fintype Q] {r : Rack A Q V} {F : A → Finset Q}
    {J : Finset (V×V)} {U T : Finset V} {g : Problem V E}

structure Completed (r : Rack A Q V) (J : Finset (V×V)) (T : Finset V) : Prop where
  size : (r.live.used ∪ fresh A Q J).card=T.card-1
  tree : Forest r.network (r.live.used ∪ fresh A Q J)
  span : spans r.network (r.live.used ∪ fresh A Q J) T

omit [DecidableEq E] in
theorem reconcile {Z : LiveSet V (Id A Q V)} {o : A×Q → Outcome}
    (ok : ∀ a, (r.item a).OK) (resp : Reply r.live Z (total V F) r.group o)
    (ag : Agrees Z.net r.network (fresh A Q J))
    (size : (Z.used ∪ fresh A Q J).card=T.card-1)
    (forest : Forest Z.net (Z.used ∪ fresh A Q J)) (sp : spans Z.net (Z.used ∪ fresh A Q J) T)
    (y : A → LiveSet Q Q)
    (eq : ∀ a, (y a).used=pulled Z.used a)
    (en : ∀ a i, Problem.embed (r.pos a) ((y a).net.ends i) = Z.net.ends (own a i)) :
    Completed ⟨fun a => (r.item a).update (F a) (y a),r.pos⟩ J T := by
  let s : Rack A Q V := ⟨fun a => (r.item a).update (F a) (y a),r.pos⟩
  have e : s.live.used = Z.used := by
    change total V (fun a => (y a).used) = _
    rw [funext eq];exact pull_total (no_extra ok resp)
  have q : Agrees Z.net s.network (Z.used ∪ fresh A Q J) := by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · obtain ⟨a,k,_,rfl⟩ := mem_local (no_extra ok resp h)
      exact (en a k).symm
    have t := ag _ h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact t
  change Completed s _ _
  constructor <;> rw [e]
  · exact size
  · exact q.forest forest
  exact fun x hx y hy => q.reach (sp x hx y hy)

theorem all_steps (good : g.Good) (ok : ∀ a, (r.item a).OK)
    (nt : T.Nonempty) (en : internal r.network r.live.used T)
    (size : r.live.used.card = T.card-1) (orig : Forest r.network r.live.used)
    (cover : inside J U) (sub : U ⊆ T) (conn : spans (pairs V) J U)
    (join : Join r.network r.live.used (fresh A Q J) (total V F)) :
    ∃ y : A → Item Q,
      (∀ a, g.Repriced (r.item a) (r.pos a) (F a) (y a)) ∧
      Completed ⟨y,r.pos⟩ J T := by
  classical
  have inc (a) : F a ⊆ (r.item a).current.used := fun i hi =>
    live_mem.mp (join.old (mem_total.mpr hi))
  have nonneg (a) : ∀ i∈(r.item a).sheet.rows, 0≤g.prices (r.item a) (r.pos a) i :=
    fun _ _ => Rat.cast_nonneg.mpr (good.len_nn _)
  choose p hp paid using fun a => transaction (ok a).valid (nonneg a) (F a)
  have pc := program ok p hp
  have insideJ : internal r.network (fresh A Q J) U :=
    inside_image.mp (by rw [project_new];exact cover)
  have connJ : spans r.network (fresh A Q J) U :=
    span_image.mp (by rw [project_new];exact conn)
  obtain ⟨Z,o,rr,fo,ag,dis,sz,tree,_,sp⟩ := pc.execute nt en size orig apart
    (fun k _ => fresh_keys r J k) insideJ sub connJ join
  choose y t eq en' using fun a => (backward rr a).native (ok a) (inc a)
  refine ⟨fun a => (r.item a).update (F a) (y a),?_,?_⟩
  · intro a
    have u := paid a (y a) _ (t a) (fun i hi => fo (a,i) (group_mem.mpr hi))
    exact Problem.changed (f:=r.pos a) (ok a) (t a) u.2
  apply reconcile ok rr ag _ tree sp y eq en'
  rw [Finset.card_union_of_disjoint dis,sz,←Finset.card_union_of_disjoint apart,join.size]
  exact size
end Rack
end ST
