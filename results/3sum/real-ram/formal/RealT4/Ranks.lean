import RealT4.ArrayCompiler

noncomputable section
namespace RealT4.Ordered
open RealT4.Circuit

/-- True entries form a prefix. All counts retain multiplicity. -/
theorem index_count {α : Type} {l : List α} (f : α → Bool)
    (hs : l.Pairwise (fun x y => f y = true → f x = true)) {j : ℕ} (hj : j < l.length) :
    (j < l.countP f ↔ f l[j] = true) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp hs
    by_cases he : f x = true
    · cases j with
      | zero => simp [he]
      | succ j =>
        rw [List.countP_cons,ite_eq_left he,List.getElem_cons_succ,Nat.succ_lt_succ_iff]
        exact ih h₁ (by simp at hj;exact hj)
    · have hz : (x::xs).countP f = 0 := List.countP_eq_zero.mpr (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hr
        · exact he
        · exact mt (h₀ z hr) he)
      have hb := List.countP_eq_zero.mp hz _ (List.getElem_mem hj)
      simp [hz,hb]

def rank (l : Block) (x : ℝ) := l.countP (fun a => decide (a.1 < x))
def upper (l : Block) (x : ℝ) := l.countP (fun a => decide (a.1 ≤ x))
theorem rank_le (l : Block) (x : ℝ) : rank l x ≤ l.length := List.countP_le_length
theorem upper_le (l : Block) (x : ℝ) : upper l x ≤ l.length := List.countP_le_length

variable {l : Block} {x y : ℝ} {h j : ℕ}

theorem rank_index (hs : ordered l) (hj : j < l.length) (x : ℝ) :
    j < rank l x ↔ l[j].1 < x := by
  unfold rank
  rw [index_count _ _ hj,decide_eq_true_eq]
  exact List.Pairwise.imp (R:=fun a b : Item => before a b=true)
    (fun {a b} hab h => decide_eq_true (lt_of_le_of_lt (of_decide_eq_true hab)
      (of_decide_eq_true h))) hs

theorem upper_index (hs : ordered l) (hj : j < l.length) (x : ℝ) :
    j < upper l x ↔ l[j].1 ≤ x := by
  unfold upper
  rw [index_count _ _ hj,decide_eq_true_eq]
  exact List.Pairwise.imp (R:=fun a b : Item => before a b=true)
    (fun {a b} hab h => decide_eq_true (le_trans (of_decide_eq_true hab)
      (of_decide_eq_true h))) hs

def occurs (l : Block) (x : ℝ) := ∃ a ∈ l, a.1=x

theorem at_rank (hs : ordered l) (hx : occurs l x) :
    rank l x < l.length ∧ (∀ h : rank l x < l.length, l[rank l x].1 = x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  have hb : rank l l[i].1 ≤ i :=
    le_of_not_gt (mt (rank_index hs hi _).mp (lt_irrefl _))
  have ht := hb.trans_lt hi
  refine ⟨ht,fun _ => le_antisymm (sorted_mono hs ht hi hb) ?_⟩
  exact le_of_not_gt (mt (rank_index hs ht _).mpr (lt_irrefl _))

theorem rank_lt (hs : ordered l) (hx : occurs l x) (y : ℝ) :
    rank l x < rank l y ↔ x < y := by
  obtain ⟨ha,hb⟩ := at_rank hs hx
  rw [rank_index hs ha,hb ha]

theorem rank_upper (hs : ordered l) (hx : occurs l x) (y : ℝ) :
    rank l x < upper l y ↔ x ≤ y := by
  obtain ⟨ha,hb⟩ := at_rank hs hx
  rw [upper_index hs ha,hb ha]

def zeroItem : Item := (0,0)
def lowerTest (v : Vec Item) (x : ℝ) (i : ℕ) :=
  decide ((get v i (x,0)).1 < x)
def upperTest (v : Vec Item) (x : ℝ) (i : ℕ) :=
  decide ((get v i (x,0)).1 ≤ x)

def low (v : Vec Item) (x : ℝ) := (Search.trace v.2.1 (lowerTest v x) v.1).1
def high (v : Vec Item) (x : ℝ) := (Search.trace v.2.1 (upperTest v x) v.1).1

theorem low_eq (hs : ordered l) (hl : l.length < 2^h) (x : ℝ) :
    low (vec h l) x = rank l x := by
  apply Search.satisfies hl _ (rank_le _ _)
  intro j hj
  simp [lowerTest,get_eq hl.le _ hj,rank_index hs hj]

theorem high_eq (hs : ordered l) (hl : l.length < 2^h) (x : ℝ) :
    high (vec h l) x = upper l x := by
  apply Search.satisfies hl _ (upper_le _ _)
  intro j hj
  simp [upperTest,get_eq hl.le _ hj,upper_index hs hj]

end RealT4.Ordered

namespace RealT4.Circuit
open RealT4.Ordered
variable {I X : Type} [Machine.Fmt X] {C : Context I X} {x : I → ℝ} {v : I → Vec Item}

def Eval.not {b : I → Bool} (e : Eval C b) : Eval C (fun i => !(b i)) := by
  let z := C.const 0
  exact (e.branch (z.lt z) (z.eq z)).change (fun i => by cases b i <;> rfl)

def Eval.le {y : I → ℝ} (p : Eval C x) (q : Eval C y) :
    Eval C (fun i => decide (x i ≤ y i)) :=
  (q.less p).not.change (fun i => by
    by_cases he : x i ≤ y i
    · simp [he,not_lt.mpr he]
    · simp [he,lt_of_not_ge he])

def Eval.low (a : Eval C v) (h : Tiny C (fun i => (v i).1)) (b : Eval C x) :
    Eval C (fun i => Ordered.low (v i) (x i)) := by
  let f := a.right.left
  let test := fun i => lowerTest (v i) (x i)
  apply Eval.search f a.left h test
  let s := traceOK f test (fun i => (v i).1)
  let c := a.left.rounds s C.vol
  let u := a.repeatUse a.left s
  let r := b.repeatUse a.left s
  exact (u.atD (h.repeatUse a.left s) c.use.right.right.mid
    (r.both (c.const 0))).left.less r

def Eval.high (a : Eval C v) (h : Tiny C (fun i => (v i).1)) (b : Eval C x) :
    Eval C (fun i => Ordered.high (v i) (x i)) := by
  let f := a.right.left
  let test := fun i => upperTest (v i) (x i)
  apply Eval.search f a.left h test
  let s := traceOK f test (fun i => (v i).1)
  let c := a.left.rounds s C.vol
  let u := a.repeatUse a.left s
  let r := b.repeatUse a.left s
  exact (u.atD (h.repeatUse a.left s) c.use.right.right.mid
    (r.both (c.const 0))).left.le r

end RealT4.Circuit
