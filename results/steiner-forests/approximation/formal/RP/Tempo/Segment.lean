import RP.Tempo.RatBits
namespace Tempo.Bin
open Cell
variable {α : Type} [Form α] {I : Type} {x : I → Cell} {l : I → List α} {n : I → ℕ}

omit [Form α] in
theorem count_eq (l : List α) : l.foldr (fun _ s => s+1) 0=l.length := by
  induction l <;> simp [*]

theorem Easy.count (h : Easy x l) : Easy x (fun i => (l i).length) := by
  have hb : Short x l (fun _ => 0) (fun _ _ s => s+1) := by
    apply Short.of_bound ((Small.const _ 2).mul h.len)
    intro i v hv
    rw [count_eq]
    exact (number_size _).2.trans
      (Nat.mul_le_mul_left _ ((rank_le _).trans hv.length_le))
  exact (h.iterate (const x 0) hb fun _ _ _ _ hs _ => hs.succ).post fun _ => count_eq _

def segmentStep (k : ℕ) (a : α) (t : List α × List α) :=
  if t.2.length < k then (t.1,a::t.2) else (a::t.1,t.2)
def segment (k : ℕ) (l : List α) := l.foldr (segmentStep k) ([],[])

omit [Form α] in
theorem segment_ok (k : ℕ) (l : List α) :
    let t := segment k l
    t.1 ++ t.2=l ∧ t.2.length=min k l.length := by
  induction l with
  | nil => simp [segment]
  | cons a l ih =>
    change (segment k l).1 ++ (segment k l).2=l ∧ (segment k l).2.length=min k l.length at ih
    have he : segment k (a::l)=segmentStep k a (segment k l) := rfl
    rw [he]
    unfold segmentStep
    split
    next h =>
      have hz := congrArg List.length ih.1
      rw [List.length_append] at hz
      have hf := List.length_eq_zero_iff.mp (show (segment k l).1.length=0 by omega)
      have hx := ih.1
      rw [hf,List.nil_append] at hx
      simp only [hf,hx,List.nil_append,List.length_cons,true_and]
      omega
    simp only [List.cons_append,ih.1,List.length_cons,true_and]
    omega

theorem segment_bound (k : ℕ) (l : List α) : length (segment k l)=1+length l := by
  have h := congrArg length (segment_ok k l).1
  rw [lengthAppend] at h
  change 1+length (segment k l).1+length (segment k l).2=_
  omega

omit [Form α] in
theorem break_eq (l : List α) (n : ℕ) :
    segment (l.length-n) l=(l.take n,l.drop n) := by
  let p := segment (l.length-n) l
  have he : p.1++p.2=l := (segment_ok ..).1
  have hn : p.1.length=min n l.length := by
    have hl : p.2.length=min (l.length-n) l.length := (segment_ok ..).2
    have := congrArg List.length he
    rw [List.length_append] at this
    omega
  have ha : l.take p.1.length=p.1 := by rw [← he,List.take_left]
  have hb : l.drop p.1.length=p.2 := by rw [← he,List.drop_left]
  rw [hn] at ha hb
  by_cases h : n ≤ l.length
  · rw [min_eq_left h] at ha hb
    exact Prod.ext ha.symm hb.symm
  rw [min_eq_right (le_of_not_ge h)] at ha hb
  rw [List.take_of_length_le (le_of_not_ge h),List.drop_eq_nil_of_le (le_of_not_ge h)]
  simp only [List.take_length,List.drop_length] at ha hb
  exact Prod.ext ha.symm hb.symm

theorem Easy.cut (h : Easy x l) (hn : Easy x n) :
    Easy x (fun i => ((l i).take (n i),(l i).drop (n i))) := by
  have hk := h.count.minus hn
  let k := fun i => (l i).length-n i
  have hb : Short x l (fun _ => ([],[])) (fun i => segmentStep (k i)) := by
    apply Short.of_bound ((Small.const _ 1).add h.bound)
    intro i t ht
    exact (segment_bound (k i) t).le.trans (Nat.add_le_add_left (portion ht) 1)
  refine (h.iterate (const _ _) hb ?_).post (fun i => break_eq ..)
  intro J j y r a t ha ht _
  exact (ht.snd.count.lt (hk.via r)).ite (ht.fst.pair (ha.cons ht.snd))
    ((ha.cons ht.fst).pair ht.snd)
end Tempo.Bin
