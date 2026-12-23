import StaticTime

namespace UnknownLocations.Cost
open OnlineRTSP.Stack OnlineRTSP.Bit
abbrev PackedJob := Nat × Rat × List Rat
def jobData (x : Job) : PackedJob := (x.id,x.time,x.row)
instance jobCodec : Codec Job := ⟨fun x => encode (jobData x)⟩
instance jobFaith : Faithful Job where
  inj := by
    intro x y h
    have e : jobData x = jobData y := Faithful.inj h
    cases x; cases y; simp_all [jobData]

variable {I : Type} {n : I → Nat} {s : I → Expr} {x y : I → Job} {l : I → List Job}

theorem job (a : Ready n s x) : Ready n s (fun i => jobData (x i)) := a

theorem distance (a : Ready n s x) (b : Ready n s y) :
    Ready n s (fun i => dist (x i) (y i)) := by
  have u := job a
  have v := job b
  have z := a.const (0:Rat)
  have t := (v.snd.snd.index u.fst).fromOpt z
  have w := (u.snd.snd.index v.fst).fromOpt z
  exact ((u.fst.eq v.fst).ite z ((u.fst.lt v.fst).ite t w)).same
    (fun i => by simp [dist,jobData]; grind)

theorem table (h : Ready n s l) : Ready n s (fun i => matrix (l i)) := by
  have pts := (h.const depot).cons h
  apply pts.mapWith
  intro z a ctx
  apply (pts.inMap ctx).mapWith
  intro w b ctx'
  exact distance (a.inMap ctx') b

theorem perm_size {X : Type} [Codec X] {a b : List X} (p : a.Perm b) :
    width a = width b := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [width_cons,width_cons,ih]
  | swap => simp only [width_cons]; omega
  | trans _ _ a b => exact a.trans b

abbrev Position {X : Type} (l : I → List X) :=
  OnlineRTSP.Bit.Visit (fun i => (l i).reverse)

theorem prior_bound {X : Type} [Codec X] {u : I → List X} (j : Position u) :
    width j.prev.reverse ≤ width (u j.i) := by
  rw [width_reverse]
  have h : j.prev.Sublist (u j.i).reverse := by rw [j.eq];exact List.sublist_append_left ..
  simpa only [width_reverse] using sub_width h

theorem rightScan {X Y : Type} [Codec X] [Codec Y] {u : I → List X}
    (h : Ready n s u) (f : I → List X → Y)
    (start : Ready n s (fun i => f i []))
    (cap : Bounded (fun j : Position u => n j.i) (fun j => width (f j.i j.prev.reverse)))
    (step : ∀ {z : Position u → Expr},
      Ready (fun j => n j.i) z (fun j => j.a) →
      Ready (fun j => n j.i) z (fun j => f j.i j.prev.reverse) →
      Ready (fun j => n j.i) z (fun j => s j.i) →
      Ready (fun j => n j.i) z (fun j => f j.i (j.a::j.prev.reverse))) :
    Ready n s (fun i => f i (u i)) := by
  have go := h.rev.calc.scan (fun i b => f i b.reverse) start.calc cap
    (fun a b c => (step a b c).calc.same (fun _ => by simp))
  exact go.use.same (fun _ => by simp)

theorem atSite (a : Ready n s x) (h : Ready n s l) :
    Ready n s (fun i => locate (x i) (l i)) := by
  apply Calc.use
  apply ((h.const depot).cons h).calc.find (fun i j => decide (dist (x i) j = 0))
  intro z b ctx
  exact (distance (a.pull OnlineRTSP.Bit.Visit.i ctx) b.use).ratEq (ctx.const 0)

theorem separate (h : Ready n s l) : Ready n s (fun i => splitSites (l i)) := by
  apply rightScan h (fun _ => splitSites) (h.const ([],[]))
  · apply ((h.bound.plus (Bounded.const _ 2)).reindex OnlineRTSP.Bit.Visit.i).le
    intro j
    have v := prior_bound j
    have hp := split_ok j.prev.reverse
    cases he : splitSites j.prev.reverse with
    | mk a b =>
      rw [he] at hp
      have := perm_size hp.1
      have := width_append b a
      rw [width_pair]; omega
  · intro z x p _
    have test := (atSite x p.fst).present
    exact (test.ite (p.fst.pair (x.cons p.snd)) ((x.cons p.fst).pair p.snd)).same
      (fun j => by rw [splitSites])

theorem split_at (a x : Job) (l : List Job) :
    let i := prior a l + 1
    l.take i ++ (x :: l.drop i) = splice a x l := by
  induction l with
  | nil => simp [splice]
  | cons j l ih =>
    by_cases e : j = a
    · subst j; simp [splice,prior,OnlineRTSP.countMarker]
    · have eq : prior a (j::l) = prior a l+1 := by simp [prior,e,OnlineRTSP.countMarker]
      simp only [eq,List.take_succ_cons,List.drop_succ_cons,List.cons_append,splice,e,↓reduceIte]
      exact congrArg (List.cons j) ih

theorem insert (a : Ready n s x) (b : Ready n s y) (h : Ready n s l) :
    Ready n s (fun i => insertAt (x i) (y i) (l i)) := by
  have test := h.mapWith (fun i j => !decide (j=x i)) (fun j ctx => (j.calc.eq (a.inMap ctx).calc).not)
  have k := test.marker.fst.add (a.const 1)
  have sp := ((h.take k).append (b.cons (h.drop k))).same
    (a':=fun i => splice (x i) (y i) (l i)) (fun i => split_at ..)
  exact ((a.calc.eq (a.const depot).calc).ite (b.cons h) sp).same
    (fun _ => by simp [insertAt])

variable {v : I → List Job}
theorem restoreTime (h : Ready n s l) (v' : Ready n s v) :
    Ready n s (fun i => restore (v i) (l i)) := by
  apply rightScan h (fun i => restore (v i)) v'
  · apply ((h.bound.plus v'.bound).reindex OnlineRTSP.Bit.Visit.i).le
    intro j
    rw [perm_size (restore_perm ..)]
    have := prior_bound j
    have := width_append j.prev.reverse (v j.i)
    omega
  · intro z j p ctx
    have a := (atSite j (v'.pull OnlineRTSP.Bit.Visit.i ctx)).fromOpt (j.const depot)
    exact insert a j p

end UnknownLocations.Cost
