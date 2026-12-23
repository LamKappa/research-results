import Candidate.VisibleBlock
namespace OnlineRTSP.Bit
open Stack Batch
variable {I J : Type} {n : I → Nat} {s : I → Expr}
    {α : Type} {A : I → Type} [ca : ∀ i, Codec (A i)]
    {l : ∀ i, List (A i)} {w : ∀ i,A i → Rat}

theorem all_bins (f : α→Rat) (k : Nat) (l : List (Block α)) (h : l.length=k+4) :
    (Batch.shrink f k l).map displayBin=
    (rankList (binSum f) (repeatN (compress f) (l.map displayBin) k)).reverse := by
  induction k generalizing l with
  | zero => rw [Batch.shrink,List.map_reverse,sorted_image,repeatN]
  | succ k ih =>
    have len := (sorting f l).1.length_eq.trans h
    rw [Batch.shrink,repeat_succ,compress,←sorted_image]
    cases eq : sortB f l with
    | nil => rw [eq] at len;simp at len
    | cons a tl =>
      cases tl with
      | nil => rw [eq] at len;simp at len
      | cons b tl =>
        rw [eq] at len
        have c := ih (.join a b::tl) (by simp only [List.length_cons] at *;omega)
        simp only [List.map_cons,paired_view] at c
        exact c

theorem Calc.contents {x : ∀ i, Bin (A i)} (h : Calc n s x) :
    Calc n s (fun i => members (x i)) := h.snd.fst.append h.snd.snd

theorem read_empty (hi : Bounded n (fun i => weight (s i))) :
    Calc n s (fun i => blankBin (A i)) := PT.const hi (.node .tip (.node .tip .tip))

theorem Calc.merged {x y : ∀ i, Bin (A i)} (h : Calc n s x) (v : Calc n s y) :
    Calc n s (fun i => pairBin (x i) (y i)) :=
  (h.code.const false).calc.pair (h.contents.pair v.contents)

theorem Apply.binSum (c : Apply n s w) :
    Apply n s (fun i => Bit.binSum (w i)) := by
  intro Z z p v ctx a
  exact (a.contents.sumOn (c.pull p ctx)).calc

theorem Calc.compress {xs : ∀ i, List (Bin (A i))} (h : Calc n s xs) (c : Apply n s w) :
    Calc n s (fun i => Bit.compress (w i) (xs i)) := by
  have data := h.rankList c.binSum
  have blank := read_empty (A:=A) data.input
  have top := (data.headD blank).merged (data.rest.headD blank)
  exact (Calc.ifThen data.rest.empty data (top.cons data.rest.rest)).same
    (fun i => (compress_eq (w i) (xs i)).symm)

end OnlineRTSP.Bit

