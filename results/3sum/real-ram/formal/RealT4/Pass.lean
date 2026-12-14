import RealT4.Merge

noncomputable section
namespace RealT4.Ordered
open RealT4.Machine

def pairUp : RunsList → RunsList
  | [] => []
  | [a] => [a]
  | a::b::r => List.merge a b before :: pairUp r

theorem pair_length (l : RunsList) : (pairUp l).length = (l.length+1)/2 := by
  induction l using List.twoStepInduction with
  | nil | singleton => simp [pairUp]
  | cons_cons a b r ih _ => rw [pairUp,List.length_cons,ih];simp only [List.length_cons];omega

theorem pair_perm (l : RunsList) : (pairUp l).flatten.Perm l.flatten := by
  induction l using List.twoStepInduction with
  | nil | singleton => exact .refl _
  | cons_cons a b r ih _ =>
    simp only [pairUp,List.flatten_cons,←List.append_assoc]
    exact (List.merge_perm_append before).append ih

def orderedAll (l : RunsList) := ∀ a ∈ l, ordered a

theorem pair_sorted (l : RunsList) (h : orderedAll l) : orderedAll (pairUp l) := by
  induction l using List.twoStepInduction with
  | nil | singleton => exact h
  | cons_cons a b r ih _ =>
    intro m hm
    rw [pairUp] at hm
    rcases List.mem_cons.mp hm with rfl|hr
    · exact compatible a b (h _ (by simp)) (h _ (by simp))
    · exact ih (fun x hx => h x (by simp [hx])) _ hr

abbrev PairState := Bool × RunsList
abbrev PairStep := ℕ × Block × PairState
def trueG [Fmt A] : Gate A Bool := .eqn (.lit 0) (.lit 0)
def falseG [Fmt A] : Gate A Bool := .ltn (.lit 0) (.lit 0)

def passStep : Code PairStep PairState :=
  let pending : Gate PairStep PairState := .snd R
  .branch pending.fst
    (.bind (.seq (.gate (.pair (.head pending.snd .nil) (.fst R))) merging)
      (.gate (.pair falseG (.cons R (.tail (.snd (.snd (.snd L))))))))
    (.gate (.pair trueG (.cons (.fst R) pending.snd)))

def passP : Code RunsList RunsList :=
  .seq (.seq (.gate (.pair (.lit 0) (.pair .arg (.pair falseG .nil)))) (.scan passStep))
    (.seq (.gate R) revP)

variable {M : ℕ}

theorem justPush (x : Block) (acc : RunsList) :
    Runs M passStep (0,x,false,acc) (true,x::acc) 24 := by
  apply Runs.branch (a:=18)
  · simp [Gate.safe]
  · change Runs M (.gate (.pair trueG (.cons (.fst R) (.snd (.snd R)))))
      ((0:ℕ),x,false,acc) (true,x::acc) 18
    exact .gate rfl (by simp [trueG,Gate.safe]) (by decide)
  · simp [Gate.size]

theorem justMerge (x y : Block) (acc : RunsList) :
    Runs M passStep (0,y,true,x::acc)
      (false, List.merge x y before :: acc) (160+350*(x.length+y.length)) := by
  apply Runs.branch (a:=150+350*(x.length+y.length))
  · simp [Gate.safe]
  · let f : Gate PairStep (Block × Block) :=
      .pair (.head (.snd (.snd R)) .nil) (.fst R)
    change Runs M (.bind (.seq (.gate f) merging)
      (.gate (.pair falseG (.cons R (.tail (.snd (.snd (.snd L))))))))
      ((0:ℕ),y,true,x::acc) _ _
    apply Runs.bind (y:=List.merge x y before) (a:=120+350*(x.length+y.length)) (b:=24)
    · exact .seq (.gate rfl (by simp [Gate.safe,f]) (by decide +revert : _ ≤ 18))
        (merge_runs x y) (by omega)
    · exact .gate rfl (by simp [Gate.safe,falseG]) (by decide)
    · omega
  · simp [Gate.size];omega

theorem pass_scan (l acc : RunsList) :
    Runs M (.scan passStep) (0,l,false,acc)
      (decide (l.length%2=1),(pairUp l).reverse++acc)
      (1+120*l.length+350*l.flatten.length) := by
  induction l using List.twoStepInduction generalizing acc with
  | nil => exact .scanNil le_rfl
  | singleton x =>
    have hg : 24+1+5 ≤ 1+120*[x].length+350*[x].flatten.length := by simp;omega
    exact .scanCons (justPush x acc) (.scanNil le_rfl) hg
  | cons_cons x y l ih _ =>
    have hv := ih (List.merge x y before::acc)
    rw [pairUp,List.reverse_cons,List.append_assoc,List.singleton_append,
      show (x::y::l).length%2=l.length%2 by simp [Nat.add_assoc]]
    refine .scanCons (justPush x acc) (.scanCons (justMerge x y acc) hv le_rfl) ?_
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

theorem pass_runs (l : RunsList) :
    Runs M passP l (pairUp l) (60+150*l.length+350*l.flatten.length) := by
  have h := pass_scan (M:=M) l []
  rw [List.append_nil] at h
  have hr := rev_runs (M:=M) (pairUp l).reverse
  rw [List.reverse_reverse,List.length_reverse,pair_length] at hr
  apply Runs.seq (y:=(decide (l.length%2=1),(pairUp l).reverse))
     (a:=25+120*l.length+350*l.flatten.length) (b:=15+12*((l.length+1)/2))
  · exact .seq (.gate rfl (by simp [Gate.safe,falseG]) (by decide : _ ≤ 20)) h (by omega)
  · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2)) hr (by omega)
  · omega

end RealT4.Ordered
