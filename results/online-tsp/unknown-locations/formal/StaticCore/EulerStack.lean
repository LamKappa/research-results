import StaticCore.PairTime
namespace OnlineRTSP.Bit
open Stack Network

variable {U : Type}
abbrev SearchStack (U : Type) := List U × Graph U × List U

def expandHead (x : U) (t : List U) (g : Graph U) (out : List U) :
    Option (U × Graph U) → SearchStack U
  | none => (t,g,x::out)
  | some (v,h) => (v::x::t,h,out)

variable [DecidableEq U]
def tourStep (q : SearchStack U) : SearchStack U :=
  match q.1 with
  | [] => q
  | x::l => expandHead x l q.2.1 q.2.2 (select x q.2.1)

omit [DecidableEq U] in
theorem repeat_add (f : U → U) (u : U) (a b : Nat) :
    repeatN f u (a+b)=repeatN f (repeatN f u a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,repeatN,ih,repeatN]

theorem depth_run (k : Nat) (x : U) (g : Graph U) (ready : g.length ≤ k) :
    let z := trace k x g
    z.left.length ≤ g.length ∧ z.calls + 2*z.left.length=2*g.length+1 ∧
    ∀ t out : List U, repeatN tourStep (x::t,g,out) z.calls =
      (t,z.left,x::(z.way++out)) := by
  induction k generalizing x g with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : g.length=0)]
    exact ⟨Nat.le_refl _,rfl,fun _ _ => rfl⟩
  | succ k ih =>
    rw [trace]
    cases e : select x g with
    | none =>
      refine ⟨Nat.le_refl _,by simp;omega,?_⟩
      intro t out;simp [repeatN,tourStep,e,expandHead]
    | some z =>
      rcases z with ⟨y,h⟩
      have decr := (select_small e).2
      have a := ih y h (by omega)
      have b := ih x (trace k y h).left (by have := a.1;omega)
      refine ⟨Nat.le_trans b.1 (Nat.le_trans a.1 (by omega)),?_,?_⟩
      · simp only [splice]
        have := a.2.1;have := b.2.1;omega
      · intro t out
        simp only [splice]
        rw [repeat_succ,show tourStep (x::t,g,out)=(y::x::t,h,out) by
          simp [tourStep,e,expandHead],repeat_add,a.2.2,b.2.2,List.append_assoc]
        rfl

theorem depth_result (x : U) (g : Graph U) :
    (repeatN tourStep ([x],g,[]) (2*g.length+1)).2.2.tail=pathOf x g := by
  let z := trace g.length x g
  have t := depth_run g.length x g (Nat.le_refl _)
  have E : z.calls + 2*z.left.length=2*g.length+1 := t.2.1
  have start := t.2.2 [] []
  rw [List.append_nil] at start
  rw [←E,repeat_add]
  have eq : repeatN tourStep ([x],g,[]) z.calls=([],z.left,x::z.way) := start
  have done (k : Nat) : repeatN tourStep ([],z.left,x::z.way) k=([],z.left,x::z.way) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [repeatN,ih];rfl
  rw [eq,done];rfl

theorem depth_count (x : U) (g : Graph U) (k : Nat) :
    let t := repeatN tourStep ([x],g,[]) k
    t.2.1.Sublist g ∧ t.1.length + t.2.2.length ≤ k+1 := by
  induction k with
  | zero => exact ⟨List.Sublist.refl _,Nat.le_refl _⟩
  | succ k ih =>
    rw [repeatN]
    generalize repeatN tourStep ([x],g,[]) k=z at ih ⊢
    rcases z with ⟨l,h,out⟩
    dsimp only at ih
    cases l with
    | nil => exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩
    | cons v l =>
      rw [tourStep];dsimp only
      cases e : select v h with
      | none =>
        simp only [expandHead,List.length_cons] at ih ⊢
        exact ⟨ih.1,by have := ih.2;omega⟩
      | some y =>
        simp only [expandHead,List.length_cons] at ih ⊢
        exact ⟨(select_small e).1.trans ih.1,by have := ih.2;omega⟩

end OnlineRTSP.Bit
