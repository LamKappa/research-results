import Candidate.CostPace
import Candidate.DependentChoices
import Candidate.BitSum
namespace OnlineRTSP.Bit
open Stack 
variable {I J : Type} {n : I → Nat} {s : I → Expr}
    {α : Type} {A : I → Type} [ca : ∀ i, Codec (A i)]
    {l : ∀ i, List (A i)} {w : ∀ i,A i → Rat}

theorem same_width [Codec α] {l m : List α} (p : l.Perm m) : width l=width m := by
  induction p with
  | nil => rfl
  | cons i _ ih => rw [width_cons,width_cons,ih]
  | swap i j l => simp only [width_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

def rankList (f : α→Rat) (l : List α) :=
  l.mergeSort (fun a b => decide (f a≤f b))

theorem stable_cons (f : α→Rat) (a : α) (l : List α) :
    rankList f (a::l)=(rankList f l).filter (fun b => decide (f b<f a)) ++
      a::(rankList f l).filter (fun b => decide (f a≤f b)) := by
  let cmp := fun x y => decide (f x≤f y)
  have trans : ∀ x y z, cmp x y → cmp y z → cmp x z := by simp [cmp];grind
  have total : ∀ x y, (cmp x y || cmp y x)=true := by simp [cmp];grind
  have pairwise := List.pairwise_mergeSort (le:=cmp) trans total (a::l)
  obtain ⟨p,q,x,y,less⟩ := List.mergeSort_cons trans total a l
  rw [x,List.pairwise_append] at pairwise
  have more := (List.pairwise_cons.mp pairwise.2.1).1
  let lt := fun b => decide (f b<f a)
  have l1 : p.filter lt=p := List.filter_eq_self.mpr
    (fun b m => by have := less b m;simp [lt,cmp] at *;grind)
  have l2 : p.filter (cmp a)=[] := List.filter_eq_nil_iff.mpr
    (fun b m => by have := less b m;grind)
  have r1 : q.filter lt=[] := List.filter_eq_nil_iff.mpr
    (fun b m => by have := more b m;simp [lt,cmp] at *;grind)
  have r2 : q.filter (cmp a)=q := List.filter_eq_self.mpr more
  change (a::l).mergeSort cmp=(l.mergeSort cmp).filter lt ++ a::(l.mergeSort cmp).filter (cmp a)
  rw [x,y,List.filter_append,List.filter_append,l1,l2,r1,r2,List.append_nil,List.nil_append]

theorem Calc.rankList (h : Calc n s l) (cost : Apply n s w) :
    Calc n s (fun i => Bit.rankList (w i) (l i)) := by
  have r := h.reverse
  have c : Calc n s (fun i => Bit.rankList (w i) (l i).reverse.reverse) := by
    have start : Calc n s (fun i => Bit.rankList (w i) ([] : List (A i)).reverse) := by
      simp only [Bit.rankList,List.reverse_nil,List.mergeSort_nil]
      exact PT.const h.input .tip
    apply r.scan (fun i v => Bit.rankList (w i) v.reverse) start
    · apply (r.bound.reindex Visit.i).le
      intro j
      rw [Bit.rankList,same_width (List.mergeSort_perm ..),width_reverse,j.eq]
      have := width_append j.prev (j.a::j.rest)
      have := width_length (j.a::j.rest)
      omega
    · intro z x sorted ctx
      have W := cost.pull Visit.i ctx
      have lim := (W.atArg x).use
      have before := sorted.filter (fun j b => decide (w j.i b<w j.i j.a)) (by
        intro p a q
        exact (W Visit.i _ q a).use.ratLt (lim.pull Visit.i q))
      have after := sorted.filter (fun j b => decide (w j.i j.a≤w j.i b)) (by
        intro p a q
        exact (lim.pull Visit.i q).ratLe (W Visit.i _ q a).use)
      exact (before.append (x.cons after)).same (fun j => by simp [stable_cons])
  exact c.same (fun _ => by rw [List.reverse_reverse])

end OnlineRTSP.Bit

