import Candidate.AssignedTimes
import Candidate.StampBits
namespace OnlineRTSP.Advance
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}

variable {tasks : V→Task V} {l : List V}

def earlierStops : List V → List (V × List V)
  | [] => []
  | x::l => (x,[])::(earlierStops l).map (fun a => (a.1,x::a.2))

def endBefore (d : Space V) (tasks : V→Task V) (x : V) (time : Rat) (l : List V) :=
  time+Network.length d x l+workOf tasks l
def segment (d : Space V) (tasks : V→Task V) (x : V) (time : Rat) (q : V × List V) :=
  Drive.go (endBefore d tasks x time q.2) q.1 ::
    block d q.1 (arrives d tasks x time q.2 q.1) (tasks q.1)

omit [DecidableEq V] in
theorem recorded_stops (l : List V) :
    earlierStops l=(Circle.prefixes l).map (fun a => (a.1,a.2.reverse.tail.reverse)) := by
  rw [←List.reverse_reverse l]
  generalize l.reverse=ys
  induction ys with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons]
    have add (u : List V) : earlierStops (u++[x])=earlierStops u++[(x,u)] := by
      induction u with
      | nil => rfl
      | cons y u j => rw [List.cons_append,earlierStops,j,List.map_append,earlierStops];rfl
    rw [add,ih,Circle.prefix_add,List.map_append]
    simp

omit [DecidableEq V] in
theorem end_shift (d : Space V) (tasks : V→Task V) (x y : V) (time : Rat) (l : List V) :
    endBefore d tasks x time (y::l)=endBefore d tasks y (time+d.d x y+(tasks y).2) l := by
  have a : workOf tasks (y::l)=(tasks y).2+workOf tasks l := rfl
  rw [endBefore,endBefore,next_length,a];grind

omit [DecidableEq V] in
theorem emit_route (d : Space V) (tasks : V→Task V) (x o : V) (time : Rat) (l : List V) :
    (column d tasks o x time l).2=
      (earlierStops l).flatMap (segment d tasks x time)++
        [Drive.go (endBefore d tasks x time l) o] := by
  induction l generalizing x time with
  | nil =>
    have e : endBefore d tasks x time []=time := by
      simp only [endBefore,empty_length,workOf,sumOn,List.foldr_nil,Rat.add_zero]
    rw [e];rfl
  | cons y l ih =>
    have e : endBefore d tasks x time []=time := by
      simp only [endBefore,empty_length,workOf,sumOn,List.foldr_nil,Rat.add_zero]
    simp only [column,earlierStops,List.flatMap_cons,List.flatMap_map,segment,
      end_shift,arrives_cons,at_start,e,ih,List.cons_append,List.append_assoc]
    rfl

end OnlineRTSP.Advance

