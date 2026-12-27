import Candidate.ExactFace

namespace OnlineRTSP.Polytope
open Network Stored

variable {I : Type} [DecidableEq I]

def coefficient (i : I) (j : I) : Nat := if j=i then 1 else 0

theorem coefficient_value {l : List I} (nd : l.Nodup) {i : I} (m : i ∈ l) (x : Vec I) :
    result l (coefficient i) x=x i := by
  have c : Join.cents (coefficient i)=unit i := by
    funext j;unfold Join.cents coefficient unit withEntry zero
    by_cases e : j=i <;> simp [e]
  rw [result,c,unit_dot nd m]

def resolve (pool l : List I) (fallback : I) (B D : Nat) :
    Nat → List (Plane I) → List I → Table I Rat
  | _,_,[] => []
  | K,P,i::is =>
    let w := coefficient i
    let q := minimumValue pool l fallback B K D P w
    (i,q) :: resolve pool l fallback B D (rowSize l K w D)
      (face (freeze w q) P) is

variable {pool l : List I} {i : I} {B K D : Nat} {P : List (Plane I)}

theorem lookup_match (all : ∀ v, v ∈ pool) (nd : l.Nodup) (m : i ∈ l)
    (ok : Restricted l B K D P) {xs : List I} (sub : xs ⊆ l) :
    ∃ x, valid l (boxed l B P) x ∧
      ∀ j ∈ xs, lookup 0 (resolve pool l i B D K P xs) j=x j := by
  induction xs generalizing P K with
  | nil =>
    obtain ⟨y,h⟩ := ok.valid
    exact ⟨y,h,by simp⟩
  | cons a xs ih =>
    obtain ⟨next,pinned,_⟩ := narrow all nd m ok (coefficient a)
    obtain ⟨x,h,agree⟩ := ih next (fun _ u => sub (.tail _ u))
    obtain ⟨earlier,eq⟩ := pinned x h
    rw [coefficient_value nd (sub (.head _))] at eq
    refine ⟨x,earlier,?_⟩
    intro v mem
    rw [resolve,lookup]
    split
    · subst v;exact eq.symm
    · exact agree v ((List.mem_cons.mp mem).resolve_left (by assumption))

def pointOf (pool l : List I) (i : I) (B K D : Nat) (P : List (Plane I)) (w : I → Nat) :=
  let q := minimumValue pool l i B K D P w
  resolve pool l i B D (rowSize l K w D) (face (freeze w q) P) l

def optimizeTable (pool l : List I) (B K : Nat) (P : List (Plane I)) (w : I → Nat) :
    Option (Table I Rat) :=
  match l with
  | [] => if P.all (fun a => decide (0 ≤ a.limit)) then some [] else none
  | i::_ => if check pool l i B K P then some (pointOf pool l i B K (gridBound l.length K) P w)
    else none

def Minimum (l : List I) (B : Nat) (P : List (Plane I)) (w : I → Nat) (x : Vec I) :=
  valid l (boxed l B P) x ∧ ∀ y, valid l (boxed l B P) y → result l w x ≤ result l w y

theorem transfer_solution (w : I → Nat) {x y : Vec I}
    (h : Minimum l B P w x) (same : ∀ i ∈ l, y i=x i) : Minimum l B P w y := by
  constructor
  · intro a m;rw [value,dot_right_eq same];exact h.1 a m
  · intro z f;rw [result,dot_right_eq same];exact h.2 z f

theorem minimum_point (all : ∀ v, v ∈ pool) (nd : l.Nodup) (m : i ∈ l)
    (ok : Restricted l B K D P) (w : I → Nat) :
    Minimum l B P w (lookup 0 (pointOf pool l i B K D P w)) := by
  obtain ⟨state,pins,obj⟩ := narrow all nd m ok w
  obtain ⟨x,h,eq⟩ := lookup_match all nd m state (xs:=l) (fun _ a => a)
  have ⟨a,b⟩ := pins _ h
  exact transfer_solution w ⟨a,fun y hi => by rw [b];exact obj y hi⟩ eq

theorem empty_valid (B : Nat) (P : List (Plane I)) (x : Vec I) :
    valid [] (boxed [] B P) x ↔ P.all (fun a => decide (0 ≤ a.limit))=true := by
  rw [rectangular List.nodup_nil]
  simp only [List.not_mem_nil,false_implies,implies_true,true_and,List.all_eq_true]
  constructor
  · intro h a m
    have u : (0:Rat) ≤ (a.limit:Rat) := h _ m
    exact decide_eq_true (Rat.intCast_nonneg.mp u)
  · intro h a m
    have u : 0 ≤ a.limit := of_decide_eq_true (h a m)
    exact Rat.intCast_nonneg.mpr u

/-- Exact primal solution, even when the feasible set has empty
    interior. An unsuccessful response means infeasibility. The integer
    bound K is on coefficients, not on the numerical objective. -/
theorem optimizer_correct (all : ∀ v, v ∈ pool) (nd : l.Nodup)
    (width : modest l K P) (pos : 0 < K) (B : Nat) (w : I → Nat) :
    match optimizeTable pool l B K P w with
    | none => ¬Substantial l B P
    | some table => Minimum l B P w (lookup 0 table) := by
  cases l with
  | nil =>
    rw [optimizeTable]
    by_cases h : P.all (fun a => decide (0 ≤ a.limit))=true
    · rw [ite_eq_left h]
      exact ⟨(empty_valid ..).mpr h,fun _ _ => Rat.le_refl⟩
    · rw [ite_eq_right h]
      rintro ⟨x,f⟩
      exact h ((empty_valid ..).mp f)
  | cons i is =>
    rw [optimizeTable]
    have h := check_iff (B:=B) all nd (List.mem_cons_self ..) width pos
    by_cases hit : check pool (i::is) i B K P=true
    · rw [ite_eq_left hit]
      exact minimum_point all nd (List.mem_cons_self ..)
        (initial_restriction B (h.mp hit) width pos) w
    · rw [ite_eq_right hit];exact fun k => hit (h.mpr k)

end OnlineRTSP.Polytope
