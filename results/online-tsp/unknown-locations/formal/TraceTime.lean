import PlanTime
namespace UnknownLocations.Cost
open OnlineRTSP.Stack OnlineRTSP.Bit
abbrev rwid := OnlineRTSP.width
def tripData (f : Trip) := (f.start,f.order)
instance tripCodec : Codec Trip := ⟨fun f => encode (tripData f)⟩
def stateData (q : State) := (q.log,q.cut,q.home,q.last,q.pending)
instance stateCodec : Codec State := ⟨fun q => encode (stateData q)⟩

variable {I : Type} {n : I → Nat} {s : I → Expr}
    {A B : List Job} {ρ : Rat} {f : Solver} {P : Planner} {q : State}

def unitCap (A : List Job) (ρ : Rat) :=
  width depot + 2*width A + rwid ρ + 4
def clockCap (A : List Job) (ρ : Rat) :=
  (A.length+1)*unitCap A ρ
def logRate (A : List Job) (ρ : Rat) :=
  8*clockCap A ρ+width A+10

structure Budget (A : List Job) (ρ : Rat) (B : List Job) (q : State) : Prop where
  pending : q.pending.Sublist B
  last : rwid q.last ≤ (B.length+1)*unitCap A ρ
  home : rwid q.home ≤ (B.length+1)*unitCap A ρ
  cut : rwid q.cut ≤ (B.length+1)*unitCap A ρ
  log : width q.log ≤ B.length*logRate A ρ+1

theorem byEnd {X : Type} {motive : List X → Prop} (b : List X) (nil : motive [])
    (push : ∀ l j, motive l → motive (l ++ [j])) : motive b := by
  rw [← List.reverse_reverse b]
  induction b.reverse with
  | nil => exact nil
  | cons j l ih => rw [List.reverse_cons];exact push _ _ ih

theorem budget (M : Calendar A) (S : Static ρ P A) (sub : B.Sublist A) :
    Budget A ρ B (B.foldl (step ρ P) init) := by
  induction B using byEnd with
  | nil =>
    have e : 1 ≤ unitCap A ρ := by unfold unitCap; omega
    constructor <;> simp [init,e,width_nil]
  | push l a ih =>
    have sl := (List.sublist_append_left _ _).trans sub
    let q := l.foldl (step ρ P) init
    have prev : Budget A ρ l q := ih sl
    have todo := prev.pending.trans sl
    have perm := S.perm q.pending todo.subset (M.rows.ids.2.sublist todo)
    have pw : width (P q.pending) ≤ width A := by rw [perm_size perm];exact sub_width todo
    have lw := walk_width depot (P q.pending)
    have tw : rwid a.time ≤ unitCap A ρ := by
      have u := width_mem (sub.subset (show a ∈ l ++ [a] by simp))
      rw [job_width] at u
      have := (rwidth a.time).1
      unfold unitCap rwid;omega
    let m := (l.length+1)*unitCap A ρ
    have lm : unitCap A ρ ≤ m := Nat.le_mul_of_pos_left _ (by omega)
    have mm : m ≤ clockCap A ρ := Nat.mul_le_mul_right _ (Nat.succ_le_succ sl.length_le)
    have al : rwid (alarm ρ P q) ≤ m := by
      unfold rwid alarm
      apply Nat.le_trans (OnlineRTSP.width_max ..)
      refine Nat.max_le.mpr ⟨prev.last,?_⟩
      apply Nat.le_trans (OnlineRTSP.width_max ..)
      refine Nat.max_le.mpr ⟨prev.home,?_⟩
      apply Nat.le_trans (OnlineRTSP.width_div ..)
      apply Nat.le_trans _ lm
      unfold unitCap rwid;omega
    have finish : rwid (next ρ P q).finish ≤ m+unitCap A ρ := by
      apply Nat.le_trans (OnlineRTSP.width_add (alarm ρ P q) (walk depot (P q.pending))) _
      unfold unitCap rwid at *
      omega
    have growLog : width (q.log ++ [next ρ P q]) ≤ (l.length+1)*logRate A ρ+1 := by
      have d := width_append q.log [next ρ P q]
      rw [width_cons,width_nil] at d
      have z : width (next ρ P q) = width (alarm ρ P q)+width (P q.pending)+1 := width_pair .. 
      have ww := (rwidth (alarm ρ P q)).2
      have ll := prev.log
      rw [Nat.succ_mul]
      change _ ≤ _+(8*clockCap A ρ+width A+10)+1
      unfold rwid at al
      omega
    rw [List.foldl_append]
    change Budget A ρ (l ++ [a]) (step ρ P q a)
    have newClock : ((l++[a]).length+1)*unitCap A ρ=m+unitCap A ρ := by
      simp only [List.length_append,List.length_singleton,Nat.succ_mul,m]
    have newLog : (l++[a]).length*logRate A ρ+1=(l.length+1)*logRate A ρ+1 := by simp
    unfold step
    split
    · constructor
      · exact List.sublist_append_right ..
      · rw [newClock]
        exact Nat.le_trans (OnlineRTSP.width_max (alarm ρ P q) a.time)
          (Nat.max_le.mpr ⟨Nat.le_trans al (by omega),Nat.le_trans tw (by omega)⟩)
      · rw [newClock];exact finish
      · rw [newClock];exact Nat.le_trans al (by omega)
      · rw [newLog];exact growLog
    · constructor
      · exact prev.pending.append (List.Sublist.refl _)
      · rw [newClock]
        exact Nat.le_trans (OnlineRTSP.width_max q.last a.time)
          (Nat.max_le.mpr ⟨Nat.le_trans prev.last (by unfold m;omega), Nat.le_trans tw (by omega)⟩)
      · rw [newClock];exact Nat.le_trans prev.home (by unfold m;omega)
      · rw [newClock];exact Nat.le_trans prev.cut (by unfold m;omega)
      · rw [newLog,Nat.succ_mul];exact Nat.le_trans prev.log (by omega)

def stateCap (A : List Job) (ρ : Rat) :=
  A.length*logRate A ρ+24*clockCap A ρ+width A+26

theorem state_size (b : Budget A ρ B q) (sub : B.Sublist A) : width q ≤ stateCap A ρ := by
  have z := sub_width (b.pending.trans sub)
  have k : (B.length+1)*unitCap A ρ ≤ clockCap A ρ :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ sub.length_le)
  have a := Nat.le_trans b.cut k
  have c := Nat.le_trans b.home k
  have t := Nat.le_trans b.last k
  have l := Nat.le_trans b.log (Nat.add_le_add_right (Nat.mul_le_mul_right _ sub.length_le) 1)
  have := (rwidth q.cut).2
  have := (rwidth q.home).2
  have := (rwidth q.last).2
  change width (stateData q) ≤ _
  simp only [stateData,width_pair,stateCap]
  unfold rwid at a c t
  omega

variable {u : I → List Job}
theorem state_bound (ρ : Rat) (h : Ready n s u) :
    Bounded n (fun i => stateCap (u i) ρ) := by
  have unit := (((Bounded.const n (width depot)).plus ((Bounded.const _ 2).times h.bound)).plus
     (Bounded.const _ (rwid ρ))).plus (Bounded.const _ 4)
  have clock := (h.lengthBound.plus (Bounded.const _ 1)).times unit
  have lg := (((Bounded.const _ 8).times clock).plus h.bound).plus (Bounded.const _ 10)
  exact (((h.lengthBound.times lg).plus ((Bounded.const _ 24).times clock)).plus
    h.bound).plus (Bounded.const _ 26)
variable {v : I → State} {x : I → Job}

theorem dataReady (h : Ready n s v) : Ready n s (fun i => stateData (v i)) := h

theorem prep_time (ρ : Rat) (eff : Efficient f) (h : Ready n s v)
    (ok : ∀ i, SiteMetric (splitSites (v i).pending).1) :
    Ready n s (fun i => alarm ρ (guarded (liftSites f)) (v i)) ∧
    Ready n s (fun i => book ρ (guarded (liftSites f)) (v i)) := by
  have data := dataReady h
  have l : Ready n s (fun i => (v i).pending) := data.snd.snd.snd.snd
  have path := plan_time eff l ok
  have w := walk_time (h.const depot) path
  have a := data.snd.snd.snd.fst.ratMax (data.snd.snd.fst.ratMax (w.ratDiv (h.const ρ)))
  have trip : Ready n s (fun i => next ρ (guarded (liftSites f)) (v i)) := a.pair path
  have log := data.fst.append (trip.cons (h.nil Trip))
  exact ⟨a,log.pair (a.pair ((a.ratAdd w).pair (a.pair (h.nil Job))))⟩

theorem add_time (h : Ready n s v) (t : Ready n s x) :
    Ready n s (fun i => add (v i) (x i)) := by
  have d := dataReady h
  exact d.fst.pair (d.snd.fst.pair (d.snd.snd.fst.pair
    ((d.snd.snd.snd.fst.ratMax (job t).snd.fst).pair (d.snd.snd.snd.snd.append (t.cons (t.nil Job))))))

theorem step_time (ρ : Rat) (eff : Efficient f) (h : Ready n s v) (t : Ready n s x)
    (ok : ∀ i, SiteMetric (splitSites (v i).pending).1) :
    Ready n s (fun i => step ρ (guarded (liftSites f)) (v i) (x i)) := by
  obtain ⟨a,b⟩ := prep_time ρ eff h ok
  have test := (dataReady h).snd.snd.snd.snd.isEmpty.not.and (a.ratLt (job t).snd.fst)
  apply (test.ite (add_time b t) (add_time h t)).same
  intro i
  simp [step,stateData,jobData]; grind

theorem run_time (p : 1 ≤ ρ) (ok : Plain ρ f) (eff : Efficient f)
    (h : Ready n s u) (m : ∀ i, Calendar (u i)) :
    Ready n s (fun i => strategy ρ f (u i)) := by
  let P := guarded (liftSites f)
  have spec (i) : Static ρ P (u i) := guard_spec (m i) p (lift_circle (m i) p ok)
  have prev (j : AtStep u) : j.prev.Sublist (u j.i) := by
    rw [j.eq];exact List.sublist_append_left ..
  have small : SmallSteps n u (fun _ => init) (fun _ => step ρ P) := by
    apply ((state_bound ρ h).reindex AtStep.i).le
    intro j;exact state_size (budget (m _) (spec _) (prev j)) (prev j)
  have start := h.foldWith (h.const init) small
    (fun a b _ => step_time ρ eff b a (fun j =>
      split_metric (m _) (((budget (m _) (spec _) (prev j)).pending.trans (prev j)).subset)))
  have sites_ok (i) : SiteMetric (splitSites ((u i).foldl (step ρ P) init).pending).1 :=
    split_metric (m i) (budget (m i) (spec i) (.refl _)).pending.subset
  have done := (prep_time ρ eff start sites_ok).2
  apply ((dataReady start).snd.snd.snd.snd.isEmpty.ite start done).same
  intro i
  simp only [stateData,strategy,run,settle,List.isEmpty_iff,P]
#print axioms run_time
end UnknownLocations.Cost
