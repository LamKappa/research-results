import Candidate.Offline2087.Joint
import Candidate.Offline2087.ListProgram

namespace Offline2087.Circle
open OnlineRTSP OnlineRTSP.Network
def divideCell (x : Rat) (t : Cell) :=
  if t.1<x ∧ x<t.2 then [(t.1,x),(x,t.2)] else [t]
def divideList (l : List Cell) (x : Rat) := l.flatMap (divideCell x)

theorem commute_cells (a b : Rat) (l : List Rat) (x : Rat) :
    cells a b (l++[x])=divideList (cells a b l) x := by
  induction l generalizing a b with
  | nil => simp [cells,divideList,divideCell]
  | cons y l ih =>
    rw [List.cons_append,cells,cells]
    split
    · rw [ih,ih];exact List.flatMap_append.symm
    · exact ih _ _

theorem list_cells (a b : Rat) (l : List Rat) :
    l.foldl divideList [(a,b)]=cells a b l := by
  have h : ∀ u, (u : List Rat).foldl divideList [(a,b)]=cells a b u := by
    intro u
    rw [←List.reverse_reverse u]
    generalize u.reverse=t
    induction t with
    | nil => rfl
    | cons x l ih => rw [List.reverse_cons,List.foldl_append,ih,commute_cells];rfl
  exact h _

theorem cell_order {a b : Rat} (h : a<b) (l : List Rat) :
    (cells a b l).Pairwise (fun x y => x.2≤y.1) := by
  induction l generalizing a b with
  | nil => simp [cells]
  | cons x l ih =>
    rw [cells];split
    · next p =>
      rw [List.pairwise_append]
      exact ⟨ih p.1,ih p.2,fun u m v k =>
        Rat.le_trans (range p.1 m).2.2.1 (range p.2 k).1⟩
    · exact ih h

theorem subdivide_bound (l : List Cell) (h : l.Pairwise (fun x y => x.2≤y.1))
    (x : Rat) : (divideList l x).length ≤ l.length+1 := by
  unfold divideList
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨p,d⟩ := List.pairwise_cons.mp h
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    by_cases k : t.1<x ∧ x<t.2
    · have fix : l.flatMap (divideCell x)=l := by
        have u (v) (m : v ∈ l) : divideCell x v=[v] := by
          have := p _ m
          rw [divideCell,ite_eq_right (by grind)]
        rw [show l.flatMap (divideCell x)=l.flatMap (fun v => [v]) from
          by rw [List.flatMap_def,List.flatMap_def,List.map_congr_left u]]
        simp
      rw [fix,divideCell,ite_eq_left k]
      simp only [List.length_cons,List.length_nil];omega
    · rw [divideCell,ite_eq_right k]
      have := ih d
      simp only [List.length_cons,List.length_nil];omega

theorem cells_bound {a b : Rat} (h : a<b) (l : List Rat) :
    (cells a b l).length ≤ l.length+1 := by
  rw [←List.reverse_reverse l];generalize l.reverse=v
  induction v with
  | nil => exact Nat.le_refl _
  | cons x v ih =>
    rw [List.reverse_cons,commute_cells,List.length_append]
    exact Nat.le_trans (subdivide_bound _ (cell_order h _) _)
      (by simp only [List.length_cons,List.length_nil];omega)

def integrate (l : List Rat) : Price.Law where
  mean f := (random 1 (by decide) l).avg (fun t => f (mid t))
  const x := Mix.const _ x
  add f g := Mix.add _ _ _
  scale c f := Mix.leftScale _ _ _
  mono h := Mix.mono _ (fun t _ => h _)

theorem exact_toss {l : List Rat} {x : Rat} (m : x ∈ l) (lo : 0≤x) (hi : x≤1) :
    (integrate l).mean (Price.toss x)=x := by
  let μ := random 1 (by decide) l
  have h (t) (m : t ∈ μ.rows) : Price.toss x (mid t)=test x (mid t) := by
    obtain ⟨a,b⟩ := mid_range (by decide : (0:Rat)<1) (l:=l) m
    have eq : Price.clamp (mid t)=mid t := ite_eq_left ⟨Rat.le_of_lt a,b⟩
    rw [Price.toss,eq,test]
  change μ.avg (fun t => Price.toss x (mid t))=x
  rw [μ.agree h]
  have v : μ.avg (fun t => test x (mid t))=clipped 1 x/1 := cdf _ (.inl m)
  rw [v,clipped];grind

end Offline2087.Circle
