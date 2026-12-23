import Candidate.SmallCase
import Candidate.BitTables
namespace OnlineRTSP.Bit
open Stack 
variable {I J A B : Type} {N : I → Nat} {s y : I → Expr} {x : I → A} {k : I → Bool}

def divideAt (l : List A) (p : A→Bool) := (l.takeWhile p,l.dropWhile p)

theorem update_at (l : List A) (p : A→Bool) (v : A) :
    divideAt (l++[v]) p =
      if (divideAt l p).2.isEmpty && p v then ((divideAt l p).1++[v],[])
        else ((divideAt l p).1,(divideAt l p).2++[v]) := by
  induction l with
  | nil => cases h : p v <;> simp [divideAt,h]
  | cons a l ih =>
    by_cases h : p a=true
    · have z (u : List A) : divideAt (a::u) p=(a::(divideAt u p).1,(divideAt u p).2) := by
        simp [divideAt,h]
      rw [List.cons_append,z,z,ih]
      by_cases e : ((divideAt l p).2.isEmpty && p v)=true <;> simp [e]
    · simp [divideAt,h]

variable {V : I→Type} [cv : ∀ i, Codec (V i)] {l : ∀ i,List (V i)} {p : ∀ i,V i→Bool}

theorem Calc.divideAt (h : Calc N s l) (perItem : Apply N s p) :
    Calc N s (fun i => Bit.divideAt (l i) (p i)) := by
  apply h.scan (fun i t => Bit.divideAt t (p i)) (PT.const h.input (.node .tip .tip))
  · have limit := h.bound.plus (Bounded.const N 2)
    apply (limit.reindex Visit.i).le
    intro j
    have v := width_append (j.prev.takeWhile (p j.i)) (j.prev.dropWhile (p j.i))
    rw [List.takeWhile_append_dropWhile] at v
    have b := width_append j.prev (j.a::j.rest)
    have := width_length (j.a::j.rest)
    rw [←j.eq] at b
    rw [Bit.divideAt,width_pair];omega
  · intro z e t ctx
    have test := (perItem Visit.i _ ctx e).use
    have v := t.fst.append e.singleton
    have w := t.snd.append e.singleton
    have blank : Calc (fun j => N j.i) z (fun j => ([]:List (V j.i))) :=
      PT.const ctx.input .tip
    exact (Calc.ifThen (t.snd.empty.and test) (v.pair blank) (t.fst.pair w)).same
      (fun j => (update_at j.prev (p j.i) j.a).symm)

theorem Calc.atPlace [∀ i, DecidableEq (V i)] [∀ i, Faithful (V i)] {v : ∀ i,V i}
    (h : Calc N s l) (x : Calc N s v) :
    Calc N s (fun i => Bit.divideAt (l i) (fun y => decide (y≠v i))) := by
  apply h.divideAt
  intro J z p y ctx a
  exact (a.eq (x.pull p ctx)).not.calc.same (fun j => by simp)

end OnlineRTSP.Bit

