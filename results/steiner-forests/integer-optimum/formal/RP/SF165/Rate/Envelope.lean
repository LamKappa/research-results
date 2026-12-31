import RP.SF165.Rate.PairPrice
import RP.SF165.Rate.Protection
import RP.SF165.Rate.AllCuts

/-! Moving a whole price panel to the actual price. Each opposing menu is
shared by all actions. The zero-price fallback -100 in 'upper' has to be
included explicitly in these maxima as well. -/
namespace R65.Rate
open Cfg

variable {m : W3}
theorem floor_upper (l : List Plan) (g : Plan → ℚ) : -100 ≤ upper l g := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih => exact ih.trans (le_max_right _ _)

theorem upper_le {l : List Plan} {g : Plan → ℚ} {x : ℚ} (hx : -100 ≤ x)
    (h : ∀ p ∈ l, g p ≤ x) : upper l g ≤ x := by
  induction l with
  | nil => exact hx
  | cons p l ih =>
    exact max_le (h p (List.mem_cons.mpr (.inl rfl)))
      (ih fun q hq => h q (List.mem_cons.mpr (.inr hq)))

theorem W3.upper (hm : m.Good) {l : List Plan} {g : Plan → ℚ} {h : Three (Plan → ℚ)}
    (hc : ∀ p ∈ l, g p ≤ m.avg (fun i => h i p)) :
    Rate.upper l g ≤ m.avg (fun i => Rate.upper l (h i)) := by
  apply upper_le (m.le_avg hm fun i => floor_upper l (h i))
  intro p hp
  exact (hc p hp).trans (m.avg_mono hm fun i => le_upper hp (h i))

theorem normal_avg (hm : m.Good) (s f : Three ℚ) (j : ℚ) :
    normMax (m.avg s) (m.avg f) j ≤ m.avg (fun i => normMax (s i) (f i) j) := by
  unfold normMax
  refine W3.max_le hm ?_ (W3.upper hm ?_)
  · simp only [basic,W3.avg_add,W3.avg_mul',W3.avg_sub,W3.avg_const hm,le_refl]
  intro p _
  simp only [ordCost,W3.avg_add,W3.avg_div,W3.avg_mul',W3.avg_sub,W3.avg_const hm,le_refl]

theorem points_min (p : Patch) (i : Fin 3) : minimum p ≤ (p i).s := by
  rcases three_cases i with rfl|rfl|rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem primary_perm {P : Plan} (hp : P ∈ primary) : ∃ t, Permits t P := by
  rcases List.mem_append.mp hp with h|h
  · exact ⟨.anchored,.atom h⟩
  exact ⟨.upgrade,.atom h⟩

theorem certified_pure {k : Kind} {p : Patch} {lo : Bool} (hw : PatchOK k p lo)
    (hm : m.Good) (sc : Bool) (j : Cut) :
    pureMax k (Point.avg m p).s (Point.avg m p).f (Point.avg m p).s sc j ≤
      m.avg (fun i => pureMax k (p i).s (p i).f (minimum p) sc j) := by
  unfold pureMax
  apply W3.upper hm
  intro P hP
  obtain ⟨t,ht⟩ := primary_perm hP
  have hs : minimum p ≤ (Point.avg m p).s := m.le_avg hm (points_min p)
  have hx := (cut_strip hw j).pure_avg hm k (minimum p) (fun i => (p i).s)
    (j == .one) sc P
  rw [avg_cut hm] at hx
  exact (ht.pure_mono hs k _ _ _ _).trans hx

theorem pair_bound (hm : m.Good) (s f : Three ℚ) (pr wide sender : Bool) :
    pairMax (m.avg s) (m.avg f) pr wide sender ≤
      m.avg (fun i => pairMax (s i) (f i) pr wide sender) := by
  have aux (ps : List Pair) :
      ps.foldr (fun p z => max (pairCost (m.avg s) (m.avg f) pr wide sender p) z) (-100) ≤
      m.avg (fun i => ps.foldr (fun p z => max (pairCost (s i) (f i) pr wide sender p) z) (-100)) := by
    induction ps with
    | nil =>
      simp only [List.foldr_nil]
      exact (m.avg_const hm (-100)).ge
    | cons p l ih =>
      simp only [List.foldr_cons]
      refine W3.max_le hm ?_ ih
      have hR : upper full (peakR (m.avg s) pr wide p.half) ≤
          m.avg (fun i => upper full (peakR (s i) pr wide p.half)) :=
        W3.upper hm (fun P _ => (peakR_price hm s pr wide p.half P).le)
      have hS : upper full (peakS (m.avg s) wide) ≤
          m.avg (fun i => upper full (peakS (s i) wide)) :=
        W3.upper hm (fun P _ => peakS_price hm s wide P)
      exact p.cost_avg hm pr wide sender s f hR hS
  exact aux pairs

theorem triple_avg (hm : m.Good) (s : Three ℚ) :
    tripleCost (m.avg s) ≤ m.avg (fun i => tripleCost (s i)) := by
  unfold tripleCost
  refine W3.max_le hm (m.avg_const hm _).ge ?_
  rw [W3.avg_sub,W3.avg_const hm,W3.avg_mul]

theorem extra_avg (hm : m.Good) (s : Three ℚ) :
    extraCost (m.avg s) ≤ m.avg (fun i => extraCost (s i)) := by
  unfold extraCost
  refine W3.max_le hm (m.avg_const hm _).ge ?_
  rw [W3.avg_sub,W3.avg_const hm,W3.avg_mul]

def relief (k : Kind) (s f : ℚ) :=
  if k.pr then (1-o)*max 0 (s-R*f) else 0

def contract (k : Kind) (s f : ℚ) : Board :=
  {guard k s true ⟨s,f⟩ with relief := relief k s f}

structure Covers (P Q : Board) : Prop where
  point : P.toPoint = Q.toPoint
  one : P.one ≤ Q.one
  two : P.two ≤ Q.two
  relief : P.relief ≤ Q.relief
  normal : ∀ b, Q.normal b ≤ P.normal b
  pureFee : ∀ g j, Q.pureFee g j ≤ P.pureFee g j
  pair : ∀ w b, Q.pair w b ≤ P.pair w b
  triple : Q.triple ≤ P.triple
  extra : Q.extra ≤ P.extra

theorem relief_le (hm : m.Good) (k : Kind) (p : Patch) (ignore : Bool) :
    m.avg (fun i => (guard k (minimum p) ignore (p i)).relief) ≤
      relief k (Point.avg m p).s (Point.avg m p).f := by
  have ho : 0 ≤ 1-o := by decide +kernel
  cases a : k.pr <;> cases ignore <;>
    simp only [relief,guard,Point.avg,a,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,
      Bool.false_eq_true,ite_false,ite_true,W3.avg_const hm,W3.avg_mul,W3.avg_sub,le_refl]
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) ho
  exact mul_nonneg ho (le_max_left _ _)

theorem covered {k : Kind} {p : Patch} {lo : Bool} (hw : PatchOK k p lo)
    (hm : m.Good) (ignore : Bool) :
    Covers (Board.avg m (panels k p ignore)) (contract k (Point.avg m p).s (Point.avg m p).f) := by
  refine ⟨rfl,?_,?_,relief_le hm k p ignore,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [Board.avg,panels,contract,guard]
  · exact W3.min_ge hm (f:=fun i => (p i).s) (g:=fun _ => 1)
      le_rfl (m.avg_const hm 1).le
  · exact W3.min_ge hm (f:=fun i => (p i).s) (g:=fun _ => 2)
      le_rfl (m.avg_const hm 2).le
  · exact fun db => normal_avg hm (fun i => (p i).s) (fun i => (p i).f) (normalJ db)
  · exact certified_pure hw hm
  · exact fun w b => pair_bound hm (fun i => (p i).s) (fun i => (p i).f) k.pr w b
  · exact triple_avg hm (fun i => (p i).s)
  exact extra_avg hm (fun i => (p i).s)

end R65.Rate
