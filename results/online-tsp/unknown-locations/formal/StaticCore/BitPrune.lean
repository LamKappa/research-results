import StaticCore.BitBisect
namespace OnlineRTSP.Bit
open Stack Join

variable {A : Type} [DecidableEq A]

def prior (a : A) (l : List A) := (countMarker (l.map (fun v => !decide (v=a)))).1

theorem erase_eq (a : A) (l : List A) :
    l.take (prior a l)++l.drop (prior a l+1)=l.erase a := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    by_cases e : v=a
    · subst v
      have h : prior a (a::l)=0 := by simp [prior,countMarker]
      rw [h,List.erase_cons_head];rfl
    · have h : prior a (v::l)=prior a l+1 := by simp [prior,e,countMarker]
      rw [h,List.take_succ_cons,List.drop_succ_cons,List.cons_append,ih,
        List.erase_cons_tail (by simpa using e)]

theorem prune_sub (c : List A → Bool) (l t : List A) : (prune c l t).Sublist t := by
  induction l generalizing t with
  | nil => exact List.Sublist.refl _
  | cons a l ih =>
    rw [prune];split
    · exact (ih _).trans List.erase_sublist
    · exact ih _

theorem prune_extend (c : List A → Bool) (l t : List A) (x : A) :
    prune c (l++[x]) t=if c ((prune c l t).erase x) then (prune c l t).erase x else prune c l t := by
  induction l generalizing t with
  | nil => simp [prune];rfl
  | cons a l ih => rw [List.cons_append,prune,prune];split <;> apply ih

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [∀ i, Codec (V i)] [∀ i, DecidableEq (V i)] [∀ i, Faithful (V i)]
    {l : ∀ i, List (V i)} {v : ∀ i, V i}

theorem Calc.erase (h : Calc n s l) (a : Calc n s v) :
    Calc n s (fun i => (l i).erase (v i)) := by
  have test := h.map (fun i x => !decide (x=v i))
    (fun v ctx => (v.eq (a.pull Visit.i ctx)).not.calc)
  have k := test.use.marker.fst
  have front : Calc n s (fun i => (l i).take (prior (v i) (l i))) := by
    apply Display.calc
    exact (h.asDisplay.values.take k).same (a':=fun i => ((l i).take (prior (v i) (l i))).map encode)
      (fun i => by simp [prior,List.map_take])
  have rest : Calc n s (fun i => (l i).drop (prior (v i) (l i)+1)) := by
    apply Display.calc
    exact (h.asDisplay.values.drop (k.add (k.const 1))).same
      (a':=fun i => ((l i).drop (prior (v i) (l i)+1)).map encode)
      (fun i => by simp [prior,List.map_drop])
  exact (front.append rest).same (fun _ => erase_eq ..)

theorem Calc.prune {c : ∀ i, List (V i) → Bool}
    (h : Calc n s l) (g : Apply n s c) :
    Calc n s (fun i => Join.prune (c i) (l i) (l i)) := by
  apply h.scan (fun i v => Join.prune (c i) v (l i)) h
  · apply (h.bound.reindex Visit.i).le
    exact fun _ => sub_width (prune_sub ..)
  · intro z head old ctx
    have smaller := old.erase head
    have ok := ((g.pull Visit.i ctx).atArg smaller).use
    exact (Calc.ifThen ok smaller old).same (fun _ => (prune_extend ..).symm)
end OnlineRTSP.Bit
