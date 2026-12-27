import Candidate.Offline2087.Priority
namespace Offline2087.Priority
open OnlineRTSP OnlineRTSP.Network Color Channel Offer Quota Island

variable {V : Type} [DecidableEq V] {q : Request V}
    {m : Fraction V V} {x y r i : V} {a : Tape V} {e : ArcId V} {g : Graph V}
    {s : Slot} {B : Nat} {T : Rat}


/-- A unique in-edge except at a root. Every vertex is reached by some root
along the indicated directions, and every such root can meet all demands
in its undirected component. -/
structure Forest (q : Request V) (g : Graph V) : Prop where
  unique : (g.map Prod.snd).Nodup
  reaches : ∀ v, ∃ r, r∉g.map Prod.snd ∧ below g r v=true
  serves : ∀ r, r∉g.map Prod.snd → ∀ v, Island.Linked g r v →
    below g r v=true ∧ q.need v≤q.level r

omit [DecidableEq V] in
theorem same_arc (k : (g.map Prod.snd).Nodup)
    {e f : Edge V} (m : e∈g) (n : f∈g) (t : e.2=f.2) : e=f := by
  induction g with
  | nil => contradiction
  | cons a g ih =>
    obtain ⟨d,c⟩ := List.nodup_cons.mp k
    rcases List.mem_cons.mp m with rfl|p <;> rcases List.mem_cons.mp n with rfl|q
    · rfl
    · exact False.elim (d (List.mem_map.mpr ⟨f,q,t.symm⟩))
    · exact False.elim (d (List.mem_map.mpr ⟨e,p,t⟩))
    · exact ih c p q

theorem direction (k : (g.map Prod.snd).Nodup) (root : r∉g.map Prod.snd) :
    ConstantOn (below g r) g := by
  intro e m
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact going (x:=e.1) (y:=e.2) m r
  intro hit
  apply Classical.byContradiction
  intro no
  have n : r≠e.2 := fun q => root (List.mem_map.mpr ⟨e,m,q.symm⟩)
  let S := fun v => below g r v && decide (v≠e.2)
  have grew : Split.closed S g := by
    intro u v p
    simp only [S,Bool.and_eq_true,decide_eq_true_eq] at p ⊢
    refine ⟨going (x:=u.1) (y:=u.2) v r p.1,?_⟩
    intro a
    have t := same_arc k v m a
    rw [t] at p;exact no p.1
  have d : S r=true := by simp [S,here,n]
  have t := close_down _ d grew hit
  simp [S] at t

def can (q : Request V) (a : Tape V) (n : Nat) (x : V) :=
  ∃ r, ¬uses a r ∧ n≤q.axis.rank r ∧ below (a.map orient) r x=true

namespace Request.Valid
variable (u : q.Valid) (v : (q.data.net m).Routed a)
include u

theorem actual (k : s ∈ (q.data.net m).slots) (y : V) :
    (q.data.net m).actual s y=true ↔ s.number≤q.axis.rank y := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
  change q.data.usable (q.data.origin (q.data.stage i)) y=true ↔ _
  rw [u.data.origin,u.usable]
  rfl

theorem base {x : V} {n : Nat} (h : (q.data.net m).eligible n x)
    (small : ∃ i, n≤q.axis.rank i) : n≤q.axis.rank x := by
  rcases h with r|⟨s,w,p,k⟩
  · have h : x=q.axis.late := List.mem_singleton.mp r
    obtain ⟨i,v⟩ := small
    rw [h];exact Nat.le_trans v (u.clock.latest (i:=i) rfl)
  · exact Nat.le_trans p ((u.actual w x).mp k)

omit u in
theorem extend {j n : Nat} {i : ArcId V} (p : i∈a) (_ : n≤i.1.number) :
    can q a j (orient i).1 → can q a j (orient i).2 := by
  rintro ⟨r,w,k,h⟩
  exact ⟨_,w,k,going (g:=a.map orient) (x:=(orient i).1) (y:=(orient i).2) (List.mem_map.mpr ⟨_,p,rfl⟩) r h⟩

include v

theorem trace (x : V) (n : Nat) (goal : n≤q.axis.rank x) : can q a n x := by
  suffices ∀ k y, q.axis.labels.length-q.axis.rank y≤k → n≤q.axis.rank y → can q a n y
      from this _ x (Nat.le_refl _) goal
  intro k
  induction k with
  | zero =>
    intro y t _
    have t₀ : q.axis.rank y<q.axis.labels.length := List.idxOf_lt_length_of_mem (u.clock.full y)
    omega
  | succ k ih =>
    intro y t d
    by_cases head : uses a y
    · obtain ⟨i,z,h⟩ := head
      obtain ⟨m₀,_,p,_⟩ := v.details z
      have high : q.axis.rank y<i.1.number := by
        have eq := u.actual m₀ (orient i).2
        rw [h] at eq p
        by_cases g : i.1.number≤q.axis.rank y
        · have := eq.mpr g;grind
        · omega
      have e : ∃ k, i.1.number≤q.axis.rank k := by
        obtain ⟨b,_,w⟩ := List.mem_map.mp m₀
        rw [←w];exact ⟨b,Nat.le_refl _⟩
      have q₀ : can q a n (orient i).2 := by
        apply v.back (n:=i.1.number) (can q a n) _ (fun _ g b => extend g b) i z (Nat.le_refl _)
        intro t₁ b
        have := u.base b e
        exact ih t₁ (by omega) (by omega)
      rw [h] at q₀;exact q₀
    · exact ⟨y,head,d,here ..⟩

omit v in
theorem forest (k : (q.data.net m).Balanced)
    {t} (hit : t ∈ (q.data.net m).direct (q.data.net m).slots) :
    Forest q (t.1.map orient) := by
  let g := t.1.map orient
  have r := ((k.loop (pre:=[]) (l:=(q.data.net m).slots) rfl).rows t hit).1
  have nd : (g.map Prod.snd).Nodup := by unfold g;rw [List.map_map];exact r.simple
  have step (x) : can q t.1 (q.axis.rank (q.start x)) x := by
    apply k.reached hit x (can q t.1 (q.axis.rank (q.start x))) _ (fun _ p n => extend p n)
    intro y h
    exact u.trace r y _ (u.base h ⟨q.start x,Nat.le_refl _⟩)
  have misses (p) (a : ¬uses t.1 p) : p∉g.map Prod.snd := by
    intro m
    obtain ⟨e,w,d⟩ := List.mem_map.mp m
    obtain ⟨i,q,rfl⟩ := List.mem_map.mp w
    exact a ⟨_,q,d⟩
  refine ⟨nd,?_,?_⟩
  · intro x
    obtain ⟨y,n,_,e⟩ := step x
    exact ⟨y,misses _ n,e⟩
  · intro y root x linked
    obtain ⟨v,n,p,reach⟩ := step x
    have d := linked (below g v) (direction nd (misses v n))
    have hit₀ : below g v x=true := reach
    rw [hit₀] at d
    have e : v=y := by
      by_cases m : v=y
      · exact m
      have s : Split.closed (fun t => decide (t≠y)) g := by
        intro a h _
        exact decide_eq_true (fun eq => root (List.mem_map.mpr ⟨_,h,eq⟩))
      have := close_down (fun v : V => decide (v≠y)) (x:=v) (decide_eq_true m) s d
      simp at this
    rw [←e]
    exact ⟨reach,Nat.le_trans (u.start x) (u.sorted p)⟩
end Request.Valid
end Offline2087.Priority
