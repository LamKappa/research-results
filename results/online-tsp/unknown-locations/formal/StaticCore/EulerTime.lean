import StaticCore.EulerStack
namespace OnlineRTSP.Bit
open Stack Network

variable {U : Type} [DecidableEq U] [Codec U]
def eulerCost (a b m : Nat) := (a+1)*(m+1)+1+(b+((a+1)*(m+1)+1)+1)+1

theorem euler_size {pool : List U} (full : ∀ x, x ∈ pool) (g : Graph U) (x : U)
    {k m : Nat} (lim : k ≤ m) :
    width (repeatN tourStep ([x],g,[]) k) ≤ eulerCost (width pool) (width g) m := by
  let z := repeatN tourStep ([x],g,[]) k
  have bound := depth_count x g k
  have a : z.1.length+z.2.2.length≤k+1 := bound.2
  have b : width z.2.1 ≤ width g := sub_width bound.1
  have cap (l : List U) (h : l.length≤m+1) : width l ≤ (width pool+1)*(m+1)+1 :=
    Nat.le_trans (width_list (l:=l) (fun v _ => width_mem (full v)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.le_refl _))
  change width (z.1,z.2.1,z.2.2) ≤ _
  rw [width_pair,width_pair,eulerCost]
  have := cap z.1 (by omega);have := cap z.2.2 (by omega)
  omega

def nextTour (g : Graph U) (out : List U) : List U → SearchStack U
  | [] => ([],g,out)
  | x::v => expandHead x v g out (select x g)

variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs l roots : ∀ i, List (V i)}
    {a b : ∀ i, V i} {e : ∀ i, Edge (V i)}
    {d : ∀ i, Space (V i)} {w : ∀ i, Edge (V i) → Rat} {g : ∀ i, Graph (V i)}

theorem Calc.tourStep {q : ∀ i, SearchStack (V i)} (h : Calc n s q) :
    Calc n s (fun i => Bit.tourStep (q i)) := by
  have u := h.snd.fst
  have w := h.snd.snd
  have next : Calc n s (fun i => nextTour (q i).2.1 (q i).2.2 (q i).1) := by
    apply h.fst.listCases (fun i => nextTour (q i).2.1 (q i).2.2)
    · have nil : Calc n s (fun i => ([] : List (V i))) := PT.const h.input .tip
      exact nil.pair h.snd
    · intro J z p x l _ ctx first rest
      have edges := u.pull p ctx
      have out := w.pull p ctx
      have action := edges.select first
      have stack := first.cons rest
      rw [show (fun j => nextTour (q (p j)).2.1 (q (p j)).2.2 (x j::l j)) =
        (fun j => expandHead (x j) (l j) (q (p j)).2.1 (q (p j)).2.2
          (Network.select (x j) (q (p j)).2.1)) by rfl]
      exact action.option (fun j => expandHead (x j) (l j) (q (p j)).2.1 (q (p j)).2.2)
        (rest.pair (edges.pair (first.cons out)))
        (fun t _ _ e v => (v.fst.cons (stack.pull t e)).pair (v.snd.pair (out.pull t e)))
  exact next.same (fun i => by
    generalize q i=p
    rcases p with ⟨x,g,y⟩;cases x <;> rfl)

theorem Pool.euler (pool : Pool n s vs) (start : Calc n s a) (h : Calc n s g) :
    Calc n s (fun i => pathOf (a i) (g i)) := by
  have raw := h.asDisplay.num
  have len : Unary n s (fun i => 2*(g i).length+1) :=
    (Unary.times (u:=fun _ => 2) (h.code.const [(),()]) raw).plus
      (v:=fun _ => 1) (h.code.const [()])
  have z := (((pool.bound.plus (Bounded.const n 1)).times (len.bound.plus
    (Bounded.const _ 1))).plus (Bounded.const _ 1))
  have cost := (z.plus ((h.bound.plus z).plus (Bounded.const _ 1))).plus (Bounded.const _ 1)
  have initial := start.singleton.pair (h.pair
    (show Calc n s (fun i => ([] : List (V i))) from PT.const h.input .tip))
  have result : Calc n s (fun i => repeatN Bit.tourStep ([a i],g i,[]) (2*(g i).length+1)) :=
    len.loop initial cost (fun i _ lim => euler_size (pool.full i) (g i) (a i) lim)
      (fun _ _ _ _ old => old.tourStep)
  exact result.snd.snd.rest.same (fun _ => depth_result ..)
end OnlineRTSP.Bit
