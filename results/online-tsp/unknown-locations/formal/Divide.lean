import OpenTime
namespace UnknownLocations.Checkpoint

variable {A l r : List Job} {x y : Job} {h : Rat}
def tip (l : List Job) := l.reverse.headD depot
def spent (l : List Job) := walk depot l - dist (tip l) depot
abbrev Halves := List Job × List Job
def extend (h : Rat) (p : Halves) (x : Job) : Halves :=
  if spent p.1 < h/9 then (p.1++[x],p.2) else (p.1,p.2++[x])
def divide (h : Rat) (l : List Job) : Halves := l.foldl (extend h) ([],[])

theorem fromTail {motive : List Job → Prop} (l : List Job) (nil : motive [])
    (append_singleton : ∀ l x, motive l → motive (l++[x])) : motive l := by
  suffices p : ∀ r, motive (List.reverse r) by simpa using p l.reverse
  intro r
  induction r with
  | nil => exact nil
  | cons x t ih => rw [List.reverse_cons];exact append_singleton _ _ ih

theorem tip_mem (l : List Job) : tip l ∈ depot::l := by
  induction l using fromTail with
  | nil => simp [tip]
  | append_singleton l x _ => simp [tip]

theorem split_price (l r : List Job) :
    walk depot (l++r) = spent l + walk (tip l) r := by
  induction l using fromTail generalizing r with
  | nil => simp [spent,tip,walk];grind
  | append_singleton l x ih =>
    have endAt : tip (l++[x]) = x := by simp [tip]
    rw [List.append_assoc,ih,show spent (l++[x]) = walk depot (l++[x]) - dist (tip (l++[x])) depot from rfl,endAt,ih,List.singleton_append,walk,walk,walk]
    grind

theorem snoc (l : List Job) (x : Job) :
    spent (l++[x]) = spent l + dist (tip l) x := by
  have endAt : tip (l++[x]) = x := by simp [tip]
  rw [spent,split_price,endAt,walk,walk];grind

theorem back (m : Calendar A) (sub : l ⊆ A) :
    dist (tip l) depot ≤ spent l := by
  induction l using fromTail with
  | nil => simp [tip,spent,walk,dist];grind
  | append_singleton l x ih =>
    have s := (List.subset_append_left ..).trans sub
    have prev := ih s
    have v := List.cons_subset_cons (a:=depot) s (tip_mem l)
    have u : x ∈ depot::A := .tail _ (sub (by simp))
    have := m.tri x u _ v depot (.head _)
    rw [snoc,show tip (l++[x]) = x by simp [tip],UnknownLocations.symm (tip l) x]
    grind

theorem joined (h : Rat) (l : List Job) :
    (divide h l).1 ++ (divide h l).2 = l ∧
    (spent (divide h l).1 < h/9 → (divide h l).2 = []) := by
  induction l using fromTail with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | append_singleton l x ih =>
    have e : divide h (l++[x]) = extend h (divide h l) x := by simp [divide]
    rw [e,extend]
    split
    · next b =>
      have z := ih.1
      rw [ih.2 b,List.append_nil] at z
      simp only [ih.2 b,z,List.append_nil,implies_true,and_self]
    · simp only [← List.append_assoc,ih.1];grind

theorem top (m : Calendar A) (sub : l ⊆ A) (pos : 0 ≤ h) (cap : walk depot l ≤ h) :
    spent (divide h l).1 ≤ 11*h/18 := by
  induction l using fromTail with
  | nil =>
    change spent [] ≤ _
    have e : spent [] = 0 := by simp [spent,tip,walk];grind
    rw [e];grind
  | append_singleton l x ih =>
    have s := (List.subset_append_left ..).trans sub
    have v : tip l ∈ depot::A := List.cons_subset_cons (a:=depot) s (tip_mem l)
    have u : x ∈ depot::A := .tail _ (sub (by simp))
    have step := m.tri (tip l) v x u depot (.head _)
    have close := m.tri (tip l) v depot (.head _) x u
    rw [UnknownLocations.symm depot x] at close
    rw [split_price,walk,walk] at cap
    have price : walk depot l ≤ h := by
      have := split_price l []
      rw [List.append_nil,walk] at this
      grind
    have e : divide h (l++[x]) = extend h (divide h l) x := by simp [divide]
    rw [e,extend]
    split
    · next b =>
      have z := (joined h l).1
      rw [(joined h l).2 b,List.append_nil] at z
      rw [z] at b
      simp only [z,snoc]
      have pay := back m s
      grind
    · exact ih s price

theorem cut (m : Calendar A) (sub : l ⊆ A) (eq : walk depot l = h) :
    h/9 ≤ spent (divide h l).1 ∧ spent (divide h l).1 ≤ 11*h/18 := by
  have hz := (shortcut m (List.nil_sublist l) sub (.head _)).1
  simp [walk,dist] at hz
  refine ⟨?_,top m sub (by grind) (by grind)⟩
  by_cases g : spent (divide h l).1 < h/9
  · have z := (joined h l).1
    rw [(joined h l).2 g,List.append_nil] at z
    have u := back m sub
    have p := split_price l []
    rw [List.append_nil,walk] at p
    grind
  · grind

end UnknownLocations.Checkpoint

namespace UnknownLocations.Checkpoint
open OnlineRTSP.Stack OnlineRTSP.Bit
variable {I : Type} {n : I → Nat} {s : I → Expr} {l : I → List Job} {h : I → Rat}

theorem tip_time (xs : Ready n s l) : Ready n s (fun i => tip (l i)) :=
  xs.rev.headD (xs.const depot)

theorem spent_time (xs : Ready n s l) : Ready n s (fun i => spent (l i)) :=
  (Cost.walk_time (xs.const depot) xs).ratSub (Cost.distance (tip_time xs) (xs.const depot))

theorem split_time (xs : Ready n s l) (budget : Ready n s h) :
    Ready n s (fun i => divide (h i) (l i)) := by
  have zero := xs.nil Job
  have cap : SmallSteps n l (fun _ => (([],[]) : Halves)) (fun i => extend (h i)) := by
    apply ((xs.bound.plus (Bounded.const _ 2)).reindex AtStep.i).le
    intro j
    have a := width_append (divide (h j.i) j.prev).1 (divide (h j.i) j.prev).2
    rw [(joined _ _).1] at a
    let p := divide (h j.i) j.prev
    change width (p.1,p.2) ≤ width (l j.i)+2
    rw [width_pair]
    have := j.prev_le
    unfold p;omega
  apply xs.foldWith (zero.pair zero) cap
  intro z x prev ctx
  have c := (spent_time prev.fst).ratLt ((budget.pull AtStep.i ctx).ratDiv (x.const (9:Rat)))
  exact (c.ite ((prev.fst.append (x.cons (x.nil Job))).pair prev.snd)
    (prev.fst.pair (prev.snd.append (x.cons (x.nil Job))))).same
    (fun j => by simp only [extend,decide_eq_true_eq])

#print axioms cut
#print axioms split_time
end UnknownLocations.Checkpoint
