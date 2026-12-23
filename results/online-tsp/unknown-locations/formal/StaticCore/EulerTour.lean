import StaticCore.Euler
namespace OnlineRTSP.Network

variable {V : Type} [DecidableEq V] {x y : V} {g : Graph V} {vs : List V}

def pathOf (x : V) (g : Graph V) := (trace g.length x g).way

structure Walks (vs : List V) (x y : V) (l : List V) : Prop where
  ends : endpoint x l=y
  includes : ∀ i ∈ vs, i ∈ x::l
  inside : ∀ i ∈ l, i ∈ vs

theorem hits_all (locality : Local vs g) (c : Covers vs [x] g)
    {a : Trip V} (h : Recorded x y g a) :
    Walks vs x y a.way ∧ a.left=[] := by
  let hit := fun i => decide (i ∈ x::a.way)
  have roots : ∀ i ∈ [x],hit i=true := by simp [hit]
  have same : ConstantOn hit g := by
    intro f mf
    rcases h.support f mf with m|⟨u,v⟩
    · have l : f.1 ∉ x::a.way := fun visited =>
        h.spent _ visited _ m (.inl rfl)
      have r : f.2 ∉ x::a.way := fun visited =>
        h.spent _ visited _ m (.inr rfl)
      exact (decide_eq_false l).trans (decide_eq_false r).symm
    · exact (decide_eq_true u).trans (decide_eq_true v).symm
  have all : ∀ i ∈ vs, i ∈ x::a.way := fun i m => of_decide_eq_true (c hit roots same i m)
  refine ⟨⟨h.finish,all,?_⟩,?_⟩
  · intro i m
    obtain ⟨e,me,n⟩ := h.original i m
    have ⟨u,v⟩ := locality e me
    unfold incident at n;grind
  · cases e : a.left with
    | nil => rfl
    | cons i is =>
      have m : i ∈ a.left := by rw [e];exact .head _
      have seen := all i.1 (locality i (h.sub m)).1
      exact False.elim (h.spent _ seen _ m (.inl rfl))

theorem euler_walk (locality : Local vs g) (c : Covers vs [x] g) (q : parity g x y) :
    Walks vs x y (pathOf x g) ∧ (pathOf x g).length=g.length ∧
      (trace g.length x g).calls=2*g.length+1 ∧
      ∀ w, symm w → sumOn (moves x (pathOf x g)) w=sumOn g w := by
  have t := runs_trace q (Nat.le_refl _)
  have ⟨u,v⟩ := hits_all locality c t
  have sz := t.size
  rw [v,List.length_nil,Nat.add_zero] at sz
  refine ⟨u,sz,by rw [t.calls,sz],?_⟩
  intro w s
  have p := t.payment w s
  rw [v] at p
  change _ = sumOn (moves x (pathOf x g)) w + 0 at p
  rw [Rat.add_zero] at p
  exact p.symm

omit [DecidableEq V] in
theorem local_union {u v : Graph V} (h : Local vs u) (q : Local vs v) :
    Local vs (u++v) := by
  intro e m
  exact (List.mem_append.mp m).elim (h e) (q e)

omit [DecidableEq V] in
theorem covered_union {u v : Graph V} {roots : List V}
    (h : Covers vs roots u) : Covers vs roots (u++v) :=
  fun color s e => h color s (fun i m => e i (List.mem_append.mpr (.inl m)))

def spanning (vs : List V) (x : V) (w : Edge V → Rat) := rootedForest vs [x] x w

theorem spanning_valid (nd : vs.Nodup) (m : x ∈ vs) (f : Edge V → Rat) :
    Local vs (spanning vs x f) ∧ Covers vs [x] (spanning vs x f) ∧
    (spanning vs x f).length+1=vs.length := by
  have p := rooted_spans (vs:=vs) (r:=x) (roots:=[x]) (.head _) (by simpa) nd f
  refine ⟨p.1,p.2.2,?_⟩
  have h : (vs.filter (fun i => decide (i ∉ [x]))) = vs.erase x := by
    have e := List.Nodup.erase_eq_filter nd x
    simp only [List.mem_singleton]
    rw [e]
    apply List.filter_congr
    intro i _
    rw [Bool.eq_iff_iff]
    simp
  have q := (List.perm_cons_erase m).length_eq
  rw [List.length_cons] at q
  rw [spanning,p.2.1,h,q]

def twice (vs : List V) (x : V) (f : Edge V → Rat) :=
  let tree := spanning vs x f
  pathOf x (tree++tree)

theorem double_actual (nd : vs.Nodup) (m : x ∈ vs) {w : Edge V → Rat} (s : symm w) :
    Walks vs x x (twice vs x w) ∧ (twice vs x w).length ≤ 2*vs.length ∧
    sumOn (moves x (twice vs x w)) w = 2*sumOn (spanning vs x w) w := by
  have ⟨a,c,size⟩ := spanning_valid nd m w
  have e : even (spanning vs x w++spanning vs x w) := by
    intro u;rw [odd_join];simp
  obtain ⟨ok,k,_,pay⟩ := euler_walk (local_union a a) (covered_union c) (even_loop x e)
  unfold twice
  refine ⟨ok,?_,?_⟩
  · rw [k,List.length_append];omega
  · rw [pay w s,sum_append];grind

end OnlineRTSP.Network
