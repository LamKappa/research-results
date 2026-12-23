import Candidate.ArcLength
namespace OnlineRTSP.Circle
open Network
variable {V : Type} {d : Space V} {o v u : V} {l vs : List V} {R h x y p q t s : Rat}
    {a b : List (V × Rat)} {z : V × Rat}


theorem window_nil (x h : Rat) : window ([] : List (V × Rat)) x h=[] := rfl

theorem window_cons (z : V × Rat) (a : List (V × Rat)) (x h : Rat) :
    window (z::a) x h =
      if inside z.2 x h then z.1::window a x h else window a x h := by
  unfold window;rw [List.filter_cons];simp only [decide_eq_true_eq];split <;> rfl

theorem window_join (a b : List (V × Rat)) (x h : Rat) :
    window (a++b) x h=window a x h++window b x h := by
  rw [window,List.filter_append,List.map_append];rfl

theorem one_or_other (lo : 0 ≤ p) (hi : p ≤ R) (live : 0 < x) (endAt : x ≤ R) :
    inside (p+R) x R ↔ ¬inside p x R := by unfold inside;grind

theorem period (loc : ∀ z ∈ a, 0 ≤ z.2 ∧ z.2 ≤ R) (lo : 0 < x) (hi : x ≤ R) :
    (window (a++a.map (shift R)) x R).Perm (a.map Prod.fst) := by
  rw [window_join]
  induction a with
  | nil => exact .nil
  | cons z a ih =>
    have m := loc z (.head _)
    have t := ih (fun _ k => loc _ (.tail z k))
    have q := one_or_other m.1 m.2 lo hi
    rw [List.map_cons,List.map_cons,window_cons,window_cons]
    simp only [shift,q]
    by_cases w : inside z.2 x R
    · simp only [w,not_true_eq_false,ite_false,ite_true,List.cons_append];exact t.cons _
    · simp only [w,not_false_eq_true,ite_true,ite_false]
      exact List.perm_middle.trans (t.cons _)

theorem disjoint_time (p x : Rat) (nn : 0 ≤ h) (lim : h ≤ R) :
    inside p x R ↔ inside p x h ∨ inside p (x+h) (R-h) := by unfold inside;grind

theorem window_cut (a : List (V × Rat)) (x : Rat) (nn : 0 ≤ h) (lim : h ≤ R) :
    (window a x h++window a (x+h) (R-h)).Perm (window a x R) := by
  induction a with
  | nil => exact .nil
  | cons z a ih =>
    rw [window_cons,window_cons,window_cons];simp only [disjoint_time z.2 x nn lim]
    by_cases k : inside z.2 x h
    · have p : ¬inside z.2 (x+h) (R-h) := by unfold inside at *;grind
      rw [ite_eq_left k,ite_eq_right p,ite_eq_left (Or.inl k)]
      exact ih.cons _
    · by_cases u : inside z.2 (x+h) (R-h)
      · rw [ite_eq_right k,ite_eq_left u,ite_eq_left (Or.inr u)]
        exact List.perm_middle.trans (ih.cons _)
      · simp only [k,u,or_self,ite_false];exact ih

theorem complement (lo : 0 < x) (hi : x ≤ via d o o l) (nn : 0 ≤ h) (lim : h ≤ via d o o l) :
    (window (turn d o l) x h++window (turn d o l) (x+h) (via d o o l-h)).Perm l := by
  refine (window_cut _ _ nn lim).trans ?_
  rw [turn,repeat_loop]
  have a := period (a:=first d o l) (fun _ m => upper_of_stamp m) lo hi
  rw [first,stamps_map] at a;exact a

end OnlineRTSP.Circle
