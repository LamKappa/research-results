import PrimTime
namespace UnknownLocations.Cost
open OnlineRTSP.Stack OnlineRTSP.Bit
variable {I : Type} {n : I → Nat} {s : I → Expr} {l : I → List Job}
    {x : I → Job} {ρ : Rat} {f : Solver}

theorem job_width (x : Job) :
    width x = width x.id + (width x.time + width x.row + 1) + 1 := by
  change width (x.id,x.time,x.row) = _
  rw [width_pair,width_pair]

theorem cost_dist (a b : Job) :
    OnlineRTSP.width (dist a b) ≤ width a + width b + 1 := by
  have read (x : Job) (k : Nat) :
      OnlineRTSP.width (x.row[k]?.getD 0) ≤ width x+1 := by
    cases e : x.row[k]? with
    | none => simp
    | some q =>
      have := width_mem (List.mem_of_getElem? e)
      have := (rwidth q).1
      simp only [Option.getD_some,job_width]; omega
  unfold dist
  split
  · simp
  · have := read a b.id; have := read b a.id; split <;> omega

theorem dist_home (x : Job) : OnlineRTSP.width (dist x depot) ≤ width x+1 := by
  unfold dist
  simp only [depot,Nat.not_lt_zero,↓reduceIte]
  split
  · simp
  · cases e : x.row[0]? with
    | none => simp
    | some q =>
      have := width_mem (List.mem_of_getElem? e)
      have := (rwidth q).1
      simp only [Option.getD_some,job_width];omega

theorem walk_width (x : Job) (l : List Job) :
    OnlineRTSP.width (walk x l) ≤ width x + 2*width l := by
  induction l generalizing x with
  | nil => rw [walk,width_nil]; have := dist_home x;omega
  | cons a l ih =>
    have := ih a
    have := cost_dist x a
    rw [walk,width_cons]
    apply Nat.le_trans (OnlineRTSP.width_add ..)
    omega

def tailPair (l : List Job) := (l.headD depot,tailCost l)

theorem tail_step (x : Job) (l : List Job) :
    tailPair (x::l) = (x,dist x (tailPair l).1 + (tailPair l).2) := by
  cases l with
  | nil => simp [tailPair,tailCost,walk,Rat.add_zero]
  | cons => rfl

theorem tail_cap (l : List Job) :
    width (tailPair l) ≤ 20*width l+width depot+12 := by
  cases l with
  | nil =>
    change width (depot,(0:Rat)) ≤ _
    rw [width_pair,width_nil]
    have := (rwidth 0).2
    rw [OnlineRTSP.width_zero] at this;omega
  | cons a l =>
    change width (a,walk a l) ≤ _
    rw [width_pair,width_cons]
    have := (rwidth (walk a l)).2
    have := walk_width a l; omega

theorem walk_time (a : Ready n s x) (h : Ready n s l) :
    Ready n s (fun i => walk (x i) (l i)) := by
  have t : Ready n s (fun i => tailPair (l i)) := by
    apply rightScan h (fun _ => tailPair) (h.const (tailPair []))
    · apply ((((Bounded.const _ 20).times h.bound).plus
        (Bounded.const _ (width depot+12))).reindex OnlineRTSP.Bit.Visit.i).le
      intro j; have := prior_bound j; have := tail_cap j.prev.reverse; omega
    · intro z v p _
      exact (v.pair ((distance v p.fst).ratAdd p.snd)).same (fun _ => (tail_step ..).symm)
  apply ((distance a t.fst).ratAdd t.snd).same
  intro i; cases l i <;> simp [tailPair,tailCost,walk,Rat.add_zero]

-- A bit-time promise only on true static matrices; no evaluation of a
-- static solver on a hidden future instance occurs in the composition.
def Efficient (f : Solver) :=
  ∀ {J : Type} {N : J → Nat} {z : J → Expr} {r : J → List Job},
    Ready N z (fun j => matrix (r j)) → (∀ j, SiteMetric (r j)) →
    Ready N z (fun j => f (matrix (r j)))

theorem plan_time (eff : Efficient f) (h : Ready n s l)
    (ok : ∀ i, SiteMetric (splitSites (l i)).1) :
    Ready n s (fun i => guarded (liftSites f) (l i)) := by
  have u := separate h
  have loc := u.fst
  have idx := eff (table loc) ok
  have pts := (h.const depot).cons loc
  have path : Ready n s (fun i => readTour f (splitSites (l i)).1) := by
    apply idx.mapWith
    intro z j ctx
    exact ((pts.inMap ctx).index j).fromOpt (j.const depot)
  have c := restoreTime u.snd path
  have b := prim_time h
  have test := (walk_time (h.const depot) c).ratLe (walk_time (h.const depot) b)
  apply (test.ite c b).same
  intro i
  simp only [liftSites,guarded,decide_eq_true_eq]
  rfl

theorem split_metric {A B : List Job} (M : Calendar A) (sub : B ⊆ A) :
    SiteMetric (splitSites B).1 := by
  have ok := split_ok B
  cases e : splitSites B with
  | mk r z =>
    rw [e] at ok
    exact induced M (((List.subset_append_right _ _).trans ok.1.subset).trans sub) ok.2.1

#print axioms plan_time
end UnknownLocations.Cost
