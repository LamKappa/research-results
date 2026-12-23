import Candidate.Dispatcher
namespace OnlineRTSP.Deterministic

def universe4 : List Index := [0,1,2,3]

theorem all4 (i : Index) : i ∈ universe4 := by
  simpa [universe4] using choices i

def Wing.endX (w : Wing) :=
  let k := if w.openY then w.t/2 else w.t/w.e
  [w.low,w.high] ++ (if w.low < k ∧ k < w.high then [k] else [])

def Wing.endY (w : Wing) (x : Rat) :=
  if w.openY then [0,x,min (w.t-x) x].eraseDups else [0]

theorem Wing.ends {w : Wing} {x y : Rat} (h : w.corner x y) :
    x ∈ w.endX ∧ y ∈ w.endY x := by
  have k {u : Rat} (a : Knot w.low w.high u x) :
      x ∈ [w.low,w.high] ++ (if w.low<u ∧ u<w.high then [u] else []) := by
    unfold Knot at a
    split <;> simp <;> grind
  cases e : w.openY
  · simp only [corner,e,Bool.false_eq_true,ite_false] at h
    simpa only [endX,endY,e,Bool.false_eq_true,ite_false,List.mem_singleton] using
      And.intro (k h.1) h.2
  · simp only [corner,e,ite_true] at h
    exact ⟨by simpa only [endX,e,ite_true] using k h.1,by
      simp [endY,e];exact h.2⟩

def axes (f : Point) (c : Rat) : List Point :=
  if c ≤ 0 then [zeroP]
  else (universe4.filter (fun i => decide (0 < f i))).map (fun i => unitAt i (c/f i))

theorem axes_hit {f : Point} {c : Rat} {p : Point} (h : AxisVertex f c p) :
    p ∈ axes f c := by
  rcases h with ⟨n,rfl⟩|⟨n,i,h,rfl⟩
  · rw [axes,ite_eq_left n];exact .head _
  · unfold axes
    rw [ite_eq_right (show ¬ c ≤ 0 by grind)]
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨all4 i,decide_eq_true h⟩,rfl⟩

def Strip.ends (b : Rat) : Strip → List Rat
  | .all => [0]
  | .early => [0,b]
  | .late => [b]

theorem Strip.ends_hit {b x : Rat} {u : Strip} (h : u.bases b x) :
    x ∈ u.ends b := by cases u <;> simpa [bases,ends] using h

def choicesWhen (s : Point) (a : Rat) : List Index :=
  if s 0+s 1+a=0 then [0] else universe4

theorem chosen_when (s : Point) (a : Rat) (j : Index) (x y sigma : Rat) (m : Point) :
    ∃ t ∈ choicesWhen s a, atVertex x y sigma s a t m = atVertex x y sigma s a j m := by
  unfold choicesWhen;split
  · rename_i e
    refine ⟨0,.head _,?_⟩
    have p : ∀ i, unitAt i 0 = zeroP := by
      intro i;funext v;simp [unitAt,zeroP,put]
    simp only [atVertex,e,p]
  · exact ⟨j,all4 j,rfl⟩

def Area.corners (g : Area) : List Status :=
  g.wing.endX.flatMap fun x =>
    (g.wing.endY x).flatMap fun y =>
      (g.slack.ends (12/1000)).flatMap fun sigma =>
        (g.avail.ends (2/100)).flatMap fun a =>
          (axes g.wing.factor (g.wing.need x y)).flatMap fun s =>
            (choicesWhen s a).flatMap fun j =>
              universe4.map fun i => atVertex x y sigma s a j (g.space i)

theorem Area.lists_all {g : Area} {v : Status} (h : g.finite v) : v ∈ g.corners := by
  obtain ⟨x,y,sigma,s,a,j,i,h,f,d,rfl⟩ := h
  obtain ⟨xv,yv⟩ := Wing.ends h.1
  obtain ⟨t,m,e⟩ := chosen_when s a j x y sigma (g.space i)
  exact List.mem_flatMap.mpr ⟨x,xv,List.mem_flatMap.mpr ⟨y,yv,
    List.mem_flatMap.mpr ⟨sigma,Strip.ends_hit d,List.mem_flatMap.mpr ⟨a,Strip.ends_hit f,
      List.mem_flatMap.mpr ⟨s,axes_hit h.2,List.mem_flatMap.mpr ⟨t,m,
        List.mem_map.mpr ⟨i,all4 i,e⟩⟩⟩⟩⟩⟩⟩

inductive Ray where
  | extra | delay | slack
  | lower (i : Index)
  | both (i : Index)

def rays (g : Area) :=
  [Ray.extra,.delay] ++ (if g.slack=.early then [] else [.slack]) ++
  universe4.map Ray.lower ++ (if g.avail=.early then [] else universe4.map Ray.both)

def Ray.raw : Ray → Record16
  | .extra => rowRent
  | .delay => rowDelay
  | .slack => rowSlack
  | .lower i => rowL i
  | .both i => rowA i

def Ray.test (v : Form) : Ray → Rat
  | .extra => v.axis 2
  | .delay => v.axis 3
  | .slack => v.clock
  | .lower i => v.axis 0+v.debit i
  | .both i => v.axis 1+v.debit i

theorem rays_suffice {g : Area} {v : Form} {Z : Rat}
    (h : ∀ r ∈ rays g, Ray.test v r ≤ Z) : v.directions g Z := by
  have first : Ray.extra ∈ rays g := by simp [rays]
  have second : Ray.delay ∈ rays g := by simp [rays]
  refine ⟨h _ first,h _ second,?_,fun j => ⟨?_,?_⟩⟩
  · intro k;exact h .slack (by simp [rays,k])
  · exact h (.lower j) (by
      apply List.mem_append.mpr
      exact .inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,all4 j,rfl⟩))))
  · intro k
    apply h (.both j)
    apply List.mem_append.mpr
    right
    rw [ite_eq_right k]
    exact List.mem_map.mpr ⟨j,all4 j,rfl⟩

theorem test_exact (r : Ray) (a : Record16) (B : Rat) :
    Ray.test (toForm B a) r = products a r.raw := by
  have z : ∀ t, dot t zeroP = 0 := by intro t;unfold dot zeroP;grind
  cases r <;> simp only [Ray.test,Ray.raw,products,rowRent,rowDelay,rowSlack,rowL,rowA,
    toForm,qa,qb,qc,qd,z,dot_unit] <;> grind

end OnlineRTSP.Deterministic
