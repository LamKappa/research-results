import StaticCore.ReverseLevels
import StaticCore.BitMinCut
namespace OnlineRTSP.Bit
open Stack Network Join Cut

variable {V : Type} (vs : List V) (w : Mask V → Rat) (pick : Finder V)

def children : List V → List (List V)
  | [] | [_] => []
  | a::b::l =>
    let t := a::b::l
    let s := pick a (pivot w pick a b l)
    [t.filter s,t.filter (neg s)]

theorem size_split (s : Mask V) (t : List V) :
    (t.filter s).length + (t.filter (neg s)).length=t.length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases e : s a <;> simp [neg,e] at ih ⊢ <;> omega

theorem children_bounds (l : List V) :
    (children w pick l).length ≤ l.length ∧
    totalBits List.length (children w pick l) ≤ l.length ∧
    ∀ t ∈ children w pick l, t.Sublist l := by
  match l with
  | [] => simp [children,totalBits]
  | [_] => simp [children,totalBits]
  | a::b::l =>
    rw [children]
    refine ⟨by simp,?_,?_⟩
    · simp only [totalBits,Nat.add_zero,size_split];exact Nat.le_refl _
    · intro t m
      rcases List.mem_cons.mp m with rfl|e
      · exact List.filter_sublist
      · rw [List.mem_singleton] at e;subst t;exact List.filter_sublist

theorem level_aggregate (l : List (List V)) :
    (l.flatMap (children w pick)).length ≤ totalBits List.length l ∧
    totalBits List.length (l.flatMap (children w pick)) ≤ totalBits List.length l := by
  induction l with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons t l ih =>
    rw [List.flatMap_cons,List.length_append,totalBits_append,totalBits]
    have r := children_bounds w pick t
    exact ⟨Nat.add_le_add r.1 ih.1,Nat.add_le_add r.2.1 ih.2⟩

theorem layer_ok (t : List V) (k : Nat) :
    let l := depthList (children w pick) t k
    l.length ≤ t.length+1 ∧ totalBits List.length l ≤ t.length ∧
      ∀ j ∈ l, j.Sublist t := by
  induction k with
  | zero => simp [depthList,totalBits]
  | succ k ih =>
    have h := level_aggregate w pick (depthList (children w pick) t k)
    rw [depthList];dsimp only
    refine ⟨Nat.le_succ_of_le (Nat.le_trans h.1 ih.2.1),Nat.le_trans h.2 ih.2.1,?_⟩
    intro j m
    obtain ⟨x,e,k⟩ := List.mem_flatMap.mp m
    exact ((children_bounds w pick x).2.2 j k).trans (ih.2.2 x e)

abbrev CutCode (V : Type) := Option (Stored.Table V Bool)

def cutAnswer (k : Nat) (l : List V) : CutCode V :=
  (search w pick k l).map (Stored.save vs)

variable [DecidableEq V]

def cutSide (s : Mask V) (b : V) (v : Stored.Table V Bool) :=
  Stored.save vs (Cut.trim s b (Stored.lookup false v))

def childAnswer (s : Mask V) (a b : V) (t : List V) (f : List V → CutCode V) :=
  match f (t.filter s) with
  | some u => some (cutSide vs s b u)
  | none => (f (t.filter (neg s))).map (cutSide vs (neg s) a)

def cutStep (f : List V → CutCode V) : List V → CutCode V
  | [] | [_] => none
  | a::b::l =>
    let t := a::b::l
    let i := pivot w pick a b l
    let s := pick a i
    if 1 ≤ w s then none
    else if toggle t s then some (Stored.save vs s)
    else childAnswer vs s a i t f

theorem cut_rule (full : ∀ v, v ∈ vs) :
    RecRule (children w pick) (cutAnswer vs w pick) (cutStep vs w pick) := by
  constructor;intro k t f z
  match t with
  | [] => rw [cutStep,cutAnswer,search];rfl
  | [_] => rw [cutStep,cutAnswer,search];rfl
  | a::b::l =>
    let s := pick a (pivot w pick a b l)
    let t := a::b::l
    have left := z (t.filter s) (.head _)
    have right := z (t.filter (neg s)) (.tail _ (.head _))
    rw [cutStep,cutAnswer,search]
    split
    · rfl
    split
    · rfl
    simp only [childAnswer,testSides]
    unfold t s at left right
    rw [left,right,cutAnswer,cutAnswer]
    cases search w pick k ((a::b::l).filter (pick a (pivot w pick a b l))) with
    | none =>
      cases search w pick k ((a::b::l).filter (neg (pick a (pivot w pick a b l)))) <;>
        simp [cutSide,Stored.exact_table full]
    | some c => simp [cutSide,Stored.exact_table full]

variable [Codec V]

omit [DecidableEq V] in
theorem cut_bounds (k : Nat) (root : List V) :
    budgetRule (children w pick) root (cutAnswer vs w pick) k
      ((width root+1)*width root+1) (footprint (width vs) 3 + 2) := by
  constructor
  · intro j _
    have h := layer_ok w pick root j
    have e := width_list (M:=width root) (l:=depthList (children w pick) root j)
      (fun v m => sub_width (h.2.2 v m))
    exact Nat.le_trans e (Nat.add_le_add (Nat.mul_le_mul_left _
       (Nat.le_trans h.1 (width_length _))) (Nat.le_refl _))
  · intro j t _
    rw [cutAnswer]
    cases search w pick j t with
    | none => change 1 ≤ _;omega
    | some s =>
      change weight (Expr.node (encode (Stored.save vs s)) .tip) ≤ _
      rw [weight_node,weight_tip]
      have b := saved_width (f:=s) (Nat.le_refl (width vs)) (fun _ _ => width_bool _)
      unfold width at *;omega

end OnlineRTSP.Bit
