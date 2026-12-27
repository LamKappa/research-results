import Candidate.Offline2087.Field
import Candidate.Offline2087.Crossings
import Candidate.Offline2087.Axis

namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} (L : List C) (w : Paint C V)
def combine := L.flatMap fun i => (w i).map (Prod.mk i)
def price [DecidableEq C] (f : Field C V) (g : Routes C V) (i : C) :=
  sumOn (paint g i) (fare f.d)

variable [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V} {r : C × V}
    {K Q : Nat} {A B : Rat}


omit [DecidableEq V] in
theorem paint_one (l : Graph V) (i j : C) :
    paint (l.map (Prod.mk i)) j=if i=j then l else [] := by
  induction l with
  | nil => simp [paint,select]
  | cons a l ih =>
    rw [List.map_cons,show (i,a)::l.map (Prod.mk i)=[(i,a)]++l.map (Prod.mk i) by rfl,
      paint_join,ih]
    have t : paint [(i,a)] j=if i=j then [a] else [] := by by_cases k : i=j <;> simp [paint,select,k]
    rw [t];split <;> rfl

omit [DecidableEq V] in
theorem painted_all (w : Paint C V) (m : L.Nodup) (i : C) :
    paint (combine L w) i=if i∈L then w i else [] := by
  induction L with
  | nil => simp [combine,paint,select]
  | cons a l ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp m
    change paint (((w a).map (Prod.mk a))++combine l w) i=_
    rw [paint_join,paint_one,ih t]
    by_cases k : i=a
    · subst i;simp [n]
    · simp [k,Ne.symm k]

omit [DecidableEq V] in
theorem paint_combine (m : Regular f) (w : Paint C V) : paint (combine f.labels w)=w :=
  funext fun i => (painted_all _ _ m.clean i).trans (ite_eq_left (m.colors i))

omit [DecidableEq V] [DecidableEq C] in
theorem seen {w : Paint C V} {L : List C} (m : e ∈ combine L w) : e.2∈w e.1 := by
  obtain ⟨i,_,a⟩ := List.mem_flatMap.mp m
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp a;exact k

omit [DecidableEq V] in
theorem each_color (g : Routes C V) (w : Edge V → Rat) (i : C) :
    sumOn (paint g i) w=sumOn g (fun e => if e.1=i then w e.2 else 0) := by
  rw [paint,select,sum_map,Rent.filter_sum]
  simp only [decide_eq_true_eq]

omit [DecidableEq V] in
theorem total_labels (m : Regular f) (g : Routes C V) (b : C → Bool) :
    sumOn f.labels (fun i => if b i then price f g i else 0)=
      sumOn g (fun e => if b e.1 then fare f.d e.2 else 0) := by
  have step (i : C) : (if b i then price f g i else 0) =
      sumOn g (fun e => if e.1=i then (if b i then fare f.d e.2 else 0) else 0) := by
    rw [price,each_color];split
    · rfl
    · simp only [ite_self,all_zero]
  rw [sumOn_congr _ (fun i _ => step i),
    commute f.labels g (fun i e => if e.1=i then (if b i then fare f.d e.2 else 0) else 0)]
  apply sumOn_congr;intro e _
  exact Offline2087.Payment.sum_one m.clean (m.colors e.1) (fun i => if b i then fare f.d e.2 else 0)

omit [DecidableEq V] in
theorem total_eq (m : Regular f) (g : Routes C V) :
    sumOn f.labels (price f g)=Blocks.total f g :=
  total_labels m g (fun _ => true)

omit [DecidableEq V] in
theorem suffix_eq (m : Regular f) (g : Routes C V) (i : C) :
    sumOn f.labels (fun j => if rank f i≤rank f j then price f g j else 0)=suffix f g i := by
  have z := total_labels m g (fun j => decide (rank f i≤rank f j))
  simpa only [suffix,decide_eq_true_eq] using z

omit [DecidableEq V] in
theorem suffix_le (f : Field C V) (g : Routes C V) (i : C) : suffix f g i≤Blocks.total f g := by
  apply sumOn_mono;intro v _
  split
  · exact Rat.le_refl
  · exact f.d.pos ..

omit [DecidableEq V] in
theorem suffix_nn (f : Field C V) (g : Routes C V) (i : C) : 0≤suffix f g i := by
  apply nn_sum;intro v _
  split
  · exact f.d.pos ..
  · exact Rat.le_refl
end Offline2087.Blocks
