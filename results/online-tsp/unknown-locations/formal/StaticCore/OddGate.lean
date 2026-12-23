import StaticCore.ThickJoin
namespace OnlineRTSP.Join
open Network Polytope

abbrev Detector (V E : Type) := Instance V E → List E → Vec E → Option (Mask V)

def Detects {V E : Type} (check : Detector V E) :=
  ∀ p l x, (∀ i ∈ l, 0 ≤ x i) →
    match check p l x with
    | none => Feasible p l x
    | some c => rhs p c=true ∧ bill l (cross p c) x<1

variable {V E : Type} {p : Instance V E} {l : List E} {w : E → Nat} {B : Nat}
    {a : Vec E} {check : Detector V E}

theorem odd_empty {s : Mask V} (o : rhs p s=true)
    (z : ¬∃ i ∈ l, cross p s i=true) {x : E → Rat} (h : Feasible p l x) : False := by
  have u := h.odd _ o
  have e : bill l (cross p s) x=0 := by
    refine Eq.trans ?_ (all_zero l)
    apply sumOn_congr
    intro i m
    have no : cross p s i=false := Bool.eq_false_iff.mpr (fun k => z ⟨i,m,k⟩)
    simp [chooseOn,no]
  rw [e] at u;grind

def negativeMask (m : Mask E) : Vec E := fun i => if m i then -1 else 0

theorem negative_cut (l : List E) (m : Mask E) (x : Vec E) :
    dot l (negativeMask m) x= -bill l m x := by
  rw [show -bill l m x=(-1)*bill l m x by grind,bill,←sum_left]
  apply sumOn_congr;intro i _
  unfold negativeMask chooseOn;split <;> grind

theorem mask_length {m : Mask E} {i : E} (inside : i ∈ l) (p : m i=true) :
    1 ≤ norm l (negativeMask m) := by
  have k := norm_ge inside (negativeMask m)
  simp only [negativeMask,p,ite_true,Polytope.mag] at k
  grind

theorem cost_length {a : Vec E} (h : (B:Rat)+1/2 < weight l a (cents w)) :
    1 ≤ norm l (cents w) := by
  by_cases u : ∃ i ∈ l, 0 < w i
  · obtain ⟨i,m,x⟩ := u
    have lo := Rat.natCast_le_natCast.mpr (show 1 ≤ w i from x)
    exact Rat.le_trans (Rat.le_trans lo (Polytope.mag_self _)) (norm_ge m (cents w))
  have z : weight l a (cents w)=0 := by
    refine Eq.trans ?_ (all_zero l)
    apply sumOn_congr;intro i m
    have q : ¬0 < w i := fun c => u ⟨i,m,c⟩
    simp only [cents,show w i=0 by omega];grind
  have := Rat.natCast_nonneg (a:=B)
  grind

variable [DecidableEq E]

def cutVector (l : List E) (p : Instance V E) (c : Mask V) (fallback : E) : Vec E :=
  if (l.any (cross p c)) then negativeMask (cross p c) else unit fallback

def query (check : Detector V E) (l : List E) (p : Instance V E) (w : E → Nat)
    (B : Nat) (fallback : E) (a : Vec E) :=
  match l.find? (fun i => decide (a i < 0)) with
  | some i => some (scale (-1) (unit i))
  | none =>
    match l.find? (fun i => decide (2 < a i)) with
    | some i => some (unit i)
    | none =>
      if (B:Rat)+1/2 < weight l a (cents w) then some (cents w)
      else (check p l a).map fun c => cutVector l p c fallback

theorem unit_length {i : E} (m : i ∈ l) : 1 ≤ norm l (unit i) := by
  have q := norm_ge m (unit i)
  rw [unit_at] at q
  exact Rat.le_trans (Polytope.mag_self _) q

theorem cut_valid {s : Mask V} (odd : rhs p s=true) (small : bill l (cross p s) a < 1)
    {i : E} (m : i ∈ l) :
    supports l (Room p l w B) (cutVector l p s i) a ∧ 1 ≤ norm l (cutVector l p s i) := by
  unfold cutVector
  split
  · rename_i e
    obtain ⟨j,mj,g⟩ := List.any_eq_true.mp e
    refine ⟨?_,mask_length mj g⟩
    intro u h
    rw [dot_diff,negative_cut,negative_cut]
    have b := h.1.odd _ odd;grind
  · rename_i e
    have z : ¬∃ j ∈ l, cross p s j=true := fun q => e (List.any_eq_true.mpr q)
    exact ⟨fun _ h => False.elim (odd_empty odd z h.1),unit_length m⟩

theorem correct_queries (test : Detects check) (nd : l.Nodup) {i : E} (m : i ∈ l) :
    Separates l (Room p l w B) (query check l p w B i) := by
  have ranges (a : Vec E) (z : l.find? (fun j => decide (a j < 0))=none) :
      ∀ j ∈ l, 0 ≤ a j := by
    intro j t
    have f := List.find?_eq_none.mp z j t
    exact Rat.not_lt.mp (fun h => f (decide_eq_true h))
  constructor
  · intro y b
    unfold query at b
    split at b
    · contradiction
    rename_i z
    have ok := test p l y (ranges y z)
    split at b
    · contradiction
    rename_i xy
    split at b
    · contradiction
    rename_i cap
    rw [Option.map_eq_none_iff.mp b] at ok
    refine ⟨ok,?_,Rat.not_lt.mp cap⟩
    intro j t
    have f := List.find?_eq_none.mp xy j t
    exact Rat.not_lt.mp (fun h => f (decide_eq_true h))
  · intro y v b
    unfold query at b
    split at b
    · rename_i j z
      obtain rfl := Option.some.inj b
      have inside := List.mem_of_find?_eq_some z
      have hy := List.find?_some z
      have h : y j < 0 := of_decide_eq_true hy
      constructor
      · intro u pos
        rw [dot_swap,dot_scale,dot_swap,unit_dot nd inside,diff]
        have := pos.1.nn _ inside;grind
      · have q := norm_ge inside (scale (-1) (unit j))
        rw [scale,unit_at] at q
        unfold Polytope.mag at q;grind
    rename_i z
    have ok := test p l y (ranges y z)
    split at b
    · rename_i j hit
      obtain rfl := Option.some.inj b
      have inside := List.mem_of_find?_eq_some hit
      have hy := List.find?_some hit
      have h : 2 < y j := of_decide_eq_true hy
      refine ⟨?_,unit_length inside⟩
      intro u pos;rw [unit_dot nd inside,diff]
      have := pos.2.1 _ inside;grind
    split at b
    · rename_i high
      obtain rfl := Option.some.inj b
      refine ⟨?_,cost_length high⟩
      intro u pos;rw [dot_diff,dot_swap _ _ u,dot_swap _ _ y]
      change weight l u (cents w)-weight l y (cents w) ≤ 0
      have := pos.2.2;grind
    obtain ⟨s,e,rfl⟩ := Option.map_eq_some_iff.mp b
    rw [e] at ok
    exact cut_valid ok.1 ok.2 m

end OnlineRTSP.Join
