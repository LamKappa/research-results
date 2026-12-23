import StaticCore.Facets
namespace OnlineRTSP.Join
open Network

variable {E : Type} {l : List E} {forms : List (Facet E)}
    {x h w : E → Rat}

def negate (h : E → Rat) := fun e => -h e

theorem neg_bill (l : List E) (m : Mask E) (h : E → Rat) :
    bill l m (negate h)= -bill l m h := by
  have eq : negate h=(fun i => (-1)*h i) := by funext i;unfold negate;grind
  rw [eq,bill_scale];grind

theorem neg_weight (l : List E) (h w : E → Rat) :
    weight l (negate h) w= -weight l h w := by
  induction l with
  | nil => change (0:Rat) = -0;grind
  | cons i l ih =>
    change (-h i)*w i+weight l (negate h) w= -(h i*w i+weight l h w)
    rw [ih];grind

theorem oriented_tangent (safe : Preserves l forms x h) (live : ∃ e ∈ l, h e ≠ 0)
    (costs : ∀ e ∈ l, 0 ≤ w e) :
    ∃ d, Preserves l forms x d ∧ weight l d w ≤ 0 ∧ ∃ i ∈ l, d i < 0 := by
  classical
  have backward : Preserves l forms x (negate h) := by
    intro a m e
    rw [neg_bill,safe _ m e];grind
  by_cases has : ∃ i ∈ l, h i < 0
  · by_cases valid : weight l h w ≤ 0
    · exact ⟨h,safe,valid,has⟩
    have yes : ∃ i ∈ l, 0 < h i := by
      apply Classical.byContradiction
      intro no
      apply valid
      have bound (i) (m : i ∈ l) : h i*w i ≤ 0 := by
        have non : h i ≤ 0 := Rat.not_lt.mp (fun t => no ⟨i,m,t⟩)
        have := Rat.mul_le_mul_of_nonneg_right non (costs i m)
        grind
      exact Rat.le_trans (sumOn_mono _ bound) (by rw [all_zero];exact Rat.le_refl)
    obtain ⟨i,m,r⟩ := yes
    exact ⟨negate h,backward,by rw [neg_weight];grind,i,m,by unfold negate;grind⟩
  · have pos (i) (m : i ∈ l) : 0 ≤ h i := Rat.not_lt.mp (fun t => has ⟨i,m,t⟩)
    have v := weight_nn pos costs
    obtain ⟨i,m,e⟩ := live
    exact ⟨negate h,backward,by rw [neg_weight];grind,
      i,m,by have := pos i m;unfold negate;grind⟩

def moveBy (x h : E → Rat) (t : Rat) := fun i => x i+t*h i

theorem paid_move (l : List E) (x h w : E → Rat) (t : Rat) :
    weight l (moveBy x h t) w=weight l x w+t*weight l h w := by
  unfold weight
  rw [←sum_left,←sumOn_add]
  apply sumOn_congr;intro i _;unfold moveBy;grind

theorem at_move (l : List E) (f : Facet E) (x h : E → Rat) (t : Rat) :
    bill l f.support (moveBy x h t) = bill l f.support x + t*bill l f.support h := by
  unfold moveBy;rw [bill_plus,bill_scale]

theorem strict_progress {I : Type} {m : List I} (p q : I → Bool)
    (imp : ∀ i ∈ m, q i=true → p i=true)
    {i : I} (mem : i ∈ m) (hit : p i=true) (no : q i=false) :
    (m.filter q).length < (m.filter p).length := by
  have sub : (m.filter q).Sublist (m.filter p) := by
    apply List.sublist_filter_iff.mpr
    refine ⟨m.filter q,List.filter_sublist,?_⟩
    exact (List.filter_eq_self.mpr (fun x k => imp x
      (List.mem_filter.mp k).1 (List.mem_filter.mp k).2)).symm
  apply Nat.lt_of_le_of_ne sub.length_le
  intro l
  have e := sub.eq_of_length l
  have t := List.mem_filter.mpr ⟨mem,hit⟩
  rw [←e] at t
  have k := (List.mem_filter.mp t).2
  rw [no] at k;contradiction

def distance (l : List E) (x h : E → Rat) (f : Facet E) :=
  (bill l f.support x-f.minimum)/(-bill l f.support h)

theorem frontier (feas : Satisfies l forms x) (safe : Preserves l forms x h)
    {e : Facet E} (inList : e ∈ forms) (move : bill l e.support h < 0) :
    ∃ t, 0 < t ∧ Satisfies l forms (moveBy x h t) ∧
      slackCount l forms (moveBy x h t) < slackCount l forms x := by
  let bounds := forms.filter (fun f => decide (bill l f.support h < 0))
  have inside : e ∈ bounds := List.mem_filter.mpr ⟨inList,decide_eq_true move⟩
  let measure := distance l x h
  have existsBest : ∃ f ∈ bounds, ∀ g ∈ bounds, measure f ≤ measure g := by
    cases v : bounds with
    | nil => rw [v] at inside;contradiction
    | cons a ls => exact ⟨_,cheapest_mem measure a ls,fun g m => cheapest_le measure a ls m⟩
  obtain ⟨f,m,least⟩ := existsBest
  obtain ⟨k,down⟩ := List.mem_filter.mp m
  have d : bill l f.support h<0 := of_decide_eq_true down
  have a := feas f k
  have q := safe f k
  have slack : f.minimum < bill l f.support x := by grind
  let t := measure f
  have product (g : Facet E) (n : bill l g.support h < 0) :
      measure g*(-bill l g.support h)=bill l g.support x-g.minimum :=
    Rat.div_mul_cancel (by grind)
  have eq : t*(-bill l f.support h)=bill l f.support x-f.minimum := product f d
  have pos : 0 < t := by
    by_cases g : 0 < t
    · exact g
    have := Rat.mul_le_mul_of_nonneg_right (show t≤0 by grind)
      (show 0≤ -bill l f.support h by grind)
    grind
  refine ⟨t,pos,?_,?_⟩
  · intro g mg
    rw [at_move]
    by_cases dd : bill l g.support h < 0
    · have a : t ≤ measure g := least _ (List.mem_filter.mpr ⟨mg,decide_eq_true dd⟩)
      have u := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ -bill l g.support h by grind)
      rw [product g dd] at u
      grind
    · have a := feas g mg
      have n := Rat.mul_nonneg (Rat.le_of_lt pos) (Rat.not_lt.mp dd)
      grind
  · unfold slackCount
    refine strict_progress _ _ ?_ k (decide_eq_true slack) (decide_eq_false ?_)
    · intro g mg active
      replace active := of_decide_eq_true active
      rw [at_move] at active
      apply decide_eq_true
      have b := feas g mg;have z := safe g mg
      by_cases hit : bill l g.support x=g.minimum
      · rw [z hit] at active;grind
      · grind
    · rw [at_move]
      grind

end OnlineRTSP.Join
