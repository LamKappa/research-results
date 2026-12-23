import Candidate.UndoPrice
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable [DecidableEq V] {q : Rat}


abbrev Cut (V : Type) := List V × Graph V × Rat
abbrev Trail (V : Type) := List (Cut V)
abbrev State (V : Type) := (Edge V → Rat) × Trail V

def single (vs roots : List V) (o : V) (p : State V) : State V :=
  let g := freeArcs vs p.1
  if (unreachable vs g roots).isEmpty then p else
    let u := block vs g roots o
    let q := price vs u o p.1
    (deduct p.1 u q,(u,g,q)::p.2)

def reduce (vs roots : List V) (o : V) (w : Edge V → Rat) : Nat → State V
  | 0 => (w,[])
  | n+1 => single vs roots o (reduce vs roots o w n)

def compute (vs roots : List V) (o : V) (w : Edge V → Rat) :=
  reduce vs roots o w (complete vs).length

def spent (l : Trail V) := sumOn l (fun v => v.2.2)

def liftBack (vs roots late : List V) : Trail V → Graph V → Graph V
  | [],g => g
  | a::as,g => liftBack vs roots late as (restore vs a.1 roots late g a.2.1)

structure Charged (vs roots : List V) (w : Edge V → Rat) (p : State V) : Prop where
  sign : Nonnegative vs p.1
  reduction : ∀ e, Within vs e → p.1 e ≤ w e
  paid : ∀ g, Delivers g roots vs → sumOn g p.1+spent p.2 ≤ sumOn g w
  refund : ∀ late g, late ⊆ roots → Local vs g →
    let back := liftBack vs roots late p.2 g
    Local vs back ∧ sumOn back w ≤ sumOn g p.1+spent p.2 ∧
      (∀ x, Found g roots x → Found back roots x) ∧
      (∀ x, Found g late x → Found back late x)

theorem Charged.start (roots : List V) (cost : Nonnegative vs w) :
    Charged vs roots w (w,[]) := by
  have z : spent ([] : Trail V)=0 := rfl
  refine ⟨cost,fun _ _ => Rat.le_refl,?_,?_⟩
  · intro g _;dsimp only;rw [z,Rat.add_zero];exact Rat.le_refl
  · intro late g _ loc
    exact ⟨loc,by dsimp only [liftBack];rw [z,Rat.add_zero];exact Rat.le_refl,
      fun _ m => m,fun _ m => m⟩

theorem Charged.next {p : State V} (h : Charged vs roots w p)
    (take : Opened vs roots u p.1 q) :
    Charged vs roots w (deduct p.1 u q,(u,freeArcs vs p.1,q)::p.2) := by
  have z : spent ((u,freeArcs vs p.1,q)::p.2)=q+spent p.2 := rfl
  refine ⟨take.reduce h.sign,
    fun e m => Rat.le_trans (take.lower h.sign e m).2 (h.reduction e m),?_,?_⟩
  · intro g cover;dsimp only;rw [z]
    have := take.charge cover
    have := h.paid _ cover;grind
  · intro late g sub loc
    let f := restore vs u roots late g (freeArcs vs p.1)
    have inside : Local vs f := restore_local loc (free_local _ _)
    obtain ⟨l,fee,r,a⟩ := h.refund late f sub inside
    refine ⟨l,?_,fun _ p => r _ (preserve_roots take.src loc (free_local _ _) sub p),
      fun _ p => a _ (preserve_late take.src loc (free_local _ _) p)⟩
    refine Rat.le_trans fee ?_
    have lim : sumOn f p.1 ≤ sumOn g (deduct p.1 u q)+q := take.charge_back h.sign loc _
    dsimp only;rw [z];grind

end OnlineRTSP.Branch
