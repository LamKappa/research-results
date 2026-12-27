import Candidate.Offline2087.CompareRoll
namespace Offline2087.Roll
open OnlineRTSP OnlineRTSP.Network Quota Color Channel Circle Island
variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {r : Roll C V} {t : Cell} {i : C} {x : V} {e : Edge V}
    {g : Paint C V} {claim : V → C} {l : C → List V}


theorem hide_cost (p : (r.caseOf t).project x=r.home) {y : V}
    (q : (r.caseOf t).project y=r.home) (i : C) : (r.caseOf t).fee i (x,y)=0 := by
  unfold Recovery.fee Recovery.cost Recovery.arc fare
  dsimp only
  rw [p,q]
  split
  · rfl
  · exact r.b.d.diag _

theorem cost_from (p : (r.caseOf t).project x=r.home) (h : r.Base)
    (i : C) (l : List V) :
    sumOn (moves x l) ((r.caseOf t).fee i)=sumOn (moves r.home l) ((r.caseOf t).fee i) := by
  cases l with
  | nil => rfl
  | cons y l =>
    have eq : (r.caseOf t).fee i (x,y)=(r.caseOf t).fee i (r.home,y) := by
      have u : (r.caseOf t).project r.home=r.home := (h.recovery t).anchor.2.2
      unfold Recovery.fee Recovery.cost Recovery.arc;dsimp only;rw [p,u]
    change (r.caseOf t).fee i (x,y)+_=(r.caseOf t).fee i (r.home,y)+_
    rw [eq]

theorem remove (h : r.Base) (i : C) (l : List V) {u : List V}
    (n : ∀ x ∈ u, r.central x=false) (t : Cell) :
    sumOn (Paint.closed r.home (u++l)) ((r.caseOf t).fee i)=
      sumOn (Paint.closed r.home l) ((r.caseOf t).fee i) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have a : (r.caseOf t).project r.home=r.home := (h.recovery t).anchor.2.2
    have b : (r.caseOf t).project x=r.home := ite_eq_right (by change ¬r.central x=true;rw [n x (.head _)];decide)
    have e := hide_cost a b i
    change (r.caseOf t).fee i (r.home,x)+sumOn (moves x ((u++l)++[r.home])) _=_
    rw [e,Rat.zero_add,cost_from b h]
    exact ih (fun _ m => n _ (.tail _ m))

theorem stripped (h : r.Base) (l : C → List V) (t : Cell) (i : C) :
    sumOn (Paint.closed r.home (r.travel l i)) ((r.caseOf t).fee i) =
      sumOn (Paint.closed r.home (l i)) ((r.caseOf t).fee i) := by
  unfold travel;split
  · exact remove h i _ (fun x m => by have := (List.mem_filter.mp m).2;grind) t
  · rfl
end Offline2087.Roll
