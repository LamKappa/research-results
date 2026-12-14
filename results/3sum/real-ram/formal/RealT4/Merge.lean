import RealT4.Concatenate

noncomputable section
namespace RealT4.Ordered
open RealT4.Machine

abbrev Item := ℝ × ℕ
abbrev Block := List Item
abbrev RunsList := List Block

def before (x y : Item) := decide (x.1 ≤ y.1)
def ordered (l : Block) := l.Pairwise (fun x y => before x y = true)
theorem compatible (a b : Block) (ha : ordered a) (hb : ordered b) :
    ordered (List.merge a b before) := by
  apply List.pairwise_merge _ _ _ _ ha hb
  · intro x y z h₁ h₂; exact decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
  · intro x y
    simp [before,le_total]

abbrev MergeSt := (Block × Block) × Block
abbrev MergeStep := ℕ × Item × MergeSt

def mergeGate : Gate MergeStep MergeSt :=
  let d : Gate MergeStep Item := .fst R
  let v : Gate MergeStep MergeSt := .snd R
  let a := v.fst.fst
  let b := v.fst.snd
  let x := a.head d
  let y := b.head d
  let first := (a.tail.pair b).pair (x.cons v.snd)
  let second := (a.pair b.tail).pair (y.cons v.snd)
  .branch a.isNil second (.branch b.isNil first (.branch (y.fst.lt x.fst) second first))

def merging : Code (Block × Block) Block :=
  .seq (.seq (.bind appendP (.gate (.pair (.lit 0) (.pair R (.pair L .nil)))))
        (.scan (.gate mergeGate)))
    (.seq (.gate R) revP)

theorem gate_safe (M : ℕ) (z : MergeStep) : mergeGate.safe M z := by
  simp only [mergeGate,Gate.safe,true_and,ite_self]

theorem merge_scan {M : ℕ} (ticks : Block) (a b c : Block)
    (h : ticks.length = a.length+b.length) :
    Runs M (.scan (.gate mergeGate)) (0,ticks,((a,b),c))
      (([],[]),(List.merge a b before).reverse++c) (1+300*ticks.length) := by
  induction ticks generalizing a b c with
  | nil =>
    simp only [List.length_nil] at h
    have ha : a=[] := List.length_eq_zero_iff.mp (by omega)
    have hb : b=[] := List.length_eq_zero_iff.mp (by omega)
    subst a b
    rw [List.nil_merge];simp only [List.reverse_nil,List.nil_append]
    exact Runs.scanNil (p:=.gate mergeGate) (by simp)
  | cons u us ih =>
    have lim : 295 + (1+300*us.length) + 5 ≤ 1+300*(u::us).length := by simp [mul_add]; omega
    have left : ∀ x xs b, us.length=xs.length+b.length →
        Runs M (.scan (.gate mergeGate)) (0,us,((xs,b),x::c))
          (([],[]),(x::(List.merge xs b before)).reverse++c) (1+300*us.length) := by
      intro x xs b he
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih xs b (x::c) he
    cases a with
    | nil =>
      cases b with
      | nil => simp at h
      | cons y ys =>
        rw [List.nil_merge]
        have h₀ := left y [] ys (by simpa using h)
        rw [List.nil_merge] at h₀
        exact .scanCons (.gate rfl (gate_safe _ _) (by decide : _ ≤ 295)) h₀ lim
    | cons x xs =>
      cases b with
      | nil =>
        rw [List.merge.eq_2 _ _ (by simp)]
        have h₀ := left x xs [] (by simpa using h)
        have he : List.merge xs [] before = xs := by cases xs <;> simp
        rw [he] at h₀
        exact .scanCons (.gate rfl (gate_safe _ _) (by decide : _ ≤ 295)) h₀ lim
      | cons y ys =>
        rw [List.merge.eq_3]
        have choose :
            mergeGate.val (0,u,((x::xs,y::ys),c)) =
            if y.1 < x.1 then ((x::xs,ys),y::c) else ((xs,y::ys),x::c) := by
          change (if decide (y.1 < x.1) then ((x::xs,ys),y::c) else ((xs,y::ys),x::c)) = _
          simp
        simp only [List.length_cons] at h
        by_cases he : y.1 < x.1
        · rw [ite_eq_left he] at choose
          rw [ite_eq_right (show ¬before x y=true by simpa [before] using he)]
          exact .scanCons (.gate choose (gate_safe _ _) (by decide : _ ≤ 295))
            (left y (x::xs) ys (by simp;omega)) lim
        · rw [ite_eq_right he] at choose
          rw [ite_eq_left (show before x y=true by simpa [before] using (le_of_not_gt he))]
          exact .scanCons (.gate choose (gate_safe _ _) (by decide : _ ≤ 295))
            (left x xs (y::ys) (by simp;omega)) lim

theorem merge_runs {M : ℕ} (xs ys : Block) :
    Runs M merging (xs,ys) (List.merge xs ys before) (100+350*(xs.length+ys.length)) := by
  have h := merge_scan (M:=M) (xs++ys) xs ys [] (by simp)
  rw [List.append_nil,List.length_append] at h
  let z := List.merge xs ys before
  have hr := rev_runs (M:=M) z.reverse
  rw [List.reverse_reverse,List.length_reverse,List.length_merge] at hr
  apply Runs.seq (y:=(([],[]),z.reverse)) (a:=70+330*(xs.length+ys.length))
      (b:=15+12*(xs.length+ys.length))
  · apply Runs.seq (y:=((0:ℕ),xs++ys,((xs,ys),[]))) (a:=62+25*xs.length)
      (b:=1+300*(xs.length+ys.length))
    · exact .bind (append_runs xs ys) (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 20)) (by omega)
    · exact h
    · omega
  · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2)) hr (by omega)
  · omega

end RealT4.Ordered
