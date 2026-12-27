import Candidate.Offline2087.StepProgram
namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Growth Quota

def slots (n k : Nat) := (n+1)*(k+1)
def blockCap (m r : Nat) := 2*m+8*r+10
def stateCap (m n k r : Nat) := 4*((blockCap m r+1)*slots n k+1)+3

private theorem cap {A : Type} [Codec A] {x : List A} {m b : Nat}
    (h : x.length ≤ b) (k : ∀ a ∈ x, Bit.width a ≤ m) :
    Bit.width x ≤ (m+1)*b+1 :=
  Nat.le_trans (width_list k) (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.le_refl _))

section
variable {V : Type} [Codec V] [Indexed V]

def room (a : Scene V) (t : Rat) :=
  stateCap (Bit.width (universeOf V)) a.vs.length a.steps
    (a.rateWidth t (Bit.width (a.test.l.map a.test.c)))

theorem fits {n r k : Nat} (u : Growth.State V)
    (count : u.groups.length ≤ n ∧ u.bought.length ≤ k ∧
      u.dual.length ≤ n*k ∧ u.asleep.length ≤ n*k)
    (width : ∀ t ∈ u.dual, OnlineRTSP.width t.amount ≤ r) :
    Bit.width u ≤ stateCap (Bit.width (universeOf V)) n k r := by
  let M := Bit.width (universeOf V)
  have s₁ : n ≤ slots n k := by unfold slots;rw [Nat.add_mul,Nat.mul_succ];omega
  have s₂ : k ≤ slots n k := by unfold slots;rw [Nat.add_mul,Nat.mul_succ];omega
  have s₃ : n*k ≤ slots n k := Nat.mul_le_mul (by omega) (by omega)
  have a (X : Side V) : Bit.width X ≤ blockCap M r := by
    have q : Bit.width X ≤ M := side_bound X;unfold blockCap;omega
  have b (e : Edge V) : Bit.width e ≤ blockCap M r := by
    have f (x : V) : Bit.width x ≤ M := width_mem (Indexed.full x)
    have x := f e.1;have y := f e.2
    change Bit.width (e.1,e.2) ≤ _
    rw [width_pair,blockCap];omega
  have c (t : Lot V) (h : t ∈ u.dual) : Bit.width t ≤ blockCap M r := by
    have f := width t h
    have x : Bit.width t.side ≤ M := side_bound _
    have y := (rwidth t.amount).2
    change Bit.width (t.side,t.amount) ≤ _
    rw [width_pair,blockCap];omega
  obtain ⟨p,q,g,j⟩ := count
  have w₁ := cap (Nat.le_trans p s₁) (fun v _ => a v)
  have w₂ := cap (Nat.le_trans q s₂) (fun e _ => b e)
  have w₃ := cap (Nat.le_trans g s₃) c
  have w₄ := cap (Nat.le_trans j s₃) (fun v _ => a v)
  change Bit.width (u.groups,u.bought,u.dual,u.asleep) ≤ stateCap M n k r
  rw [width_pair,width_pair,width_pair,stateCap]
  omega

theorem stored [DecidableEq V] {b : Scene V} {a : Rat} (input : b.Ready)
    (p : 0 ≤ a) (gen : ¬ SmallPoint b.test.height a) (k : Nat) (m : k ≤ b.steps) :
    Bit.width (Bit.repeatN (b.atPrice a).step (Growth.empty b.vs) k) ≤ room b a := by
  have wm (e) (h : e ∈ b.test.l) : OnlineRTSP.width (b.test.c e) ≤ Bit.width (b.test.l.map b.test.c) :=
    Nat.le_trans (rwidth _).1 (width_mem (List.mem_map.mpr ⟨_,h,rfl⟩))
  obtain ⟨_,c⟩ := widths input p gen wm k m
  obtain ⟨u,v,w,x⟩ := sizes (input.data p) k
  exact fits _ ⟨u,Nat.le_trans v m,Nat.le_trans w (Nat.mul_le_mul_left _ m),
    Nat.le_trans x (Nat.mul_le_mul_left _ m)⟩ c
end

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [cvx : ∀ i, Indexed (V i)]
    {b : ∀ i, Scene (V i)} {a : I → Rat}

omit dv fv cvx cv in
theorem width_poly {m k B w c : I → Nat}
    (h : Bounded n m) (l : Bounded n k) (t : Bounded n B) (w₀ : Bounded n w)
    (u : Bounded n c) :
    Bounded n (fun i => payWidth (m i) (k i) (B i) (w i) (c i)) :=
  (((t.plus w₀).plus ((h.times ((t.plus u).plus (Bounded.const _ 1))).plus
    (Bounded.const _ 1))).plus (Bounded.const _ 1)).plus
      ((Bounded.const _ 1).plus (l.times (Bounded.const _ 2)))

omit dv fv cvx cv in
theorem cap_poly {m k w r : I → Nat} (h : Bounded n m) (l : Bounded n k)
    (t : Bounded n w) (u : Bounded n r) :
    Bounded n (fun i => stateCap (m i) (k i) (w i) (r i)) := by
  have z := (l.plus (Bounded.const n 1)).times (t.plus (Bounded.const n 1))
  have v := (((Bounded.const n 2).times h).plus ((Bounded.const n 8).times u)).plus
    (Bounded.const n 10)
  exact ((Bounded.const n 4).times (((v.plus (Bounded.const n 1)).times z).plus
    (Bounded.const n 1))).plus (Bounded.const n 3)

theorem run (data : Fixed n s V (fun i => (b i).atPrice (a i)))
    (coeff : Ready n s (fun i => (b i).test.B)) (valid : ∀ i, (b i).Ready)
    (pos : ∀ i, 0 ≤ a i) (gen : ∀ i, ¬ SmallPoint (b i).test.height (a i)) :
    Calc n s (fun i => ((b i).atPrice (a i)).run) := by
  have list : Calc n s (fun i => (b i).vs) := data.vertices
  have l : Calc n s (fun i => (b i).test.l) :=
    list.graph.same (fun i => (valid i).catalogue.symm)
  have time : Ready n s a := data.atTime
  have fees : Calc n s (fun i => ((b i).test.l.map (b i).test.c)) := l.vector data.prices
  have fuel : Unary n s (fun i => (b i).steps) :=
    (Unary.times (u:=fun _ => 3) (time.const [(),(),()]) list.asDisplay.num).plus
      (v:=fun _ => 1) (time.const [()])
  have r : Bounded n (fun i => room (b i) (a i)) :=
    cap_poly data.pool.bound list.asDisplay.num.bound fuel.bound
      (width_poly l.asDisplay.num.bound fuel.bound coeff.digits time.ratBound fees.bound)
  have nilG : Calc n s (fun i => ([] : Graph (V i))) := PT.const list.input .tip
  have nilT : Calc n s (fun i => ([] : List (Lot (V i)))) := PT.const list.input .tip
  have nilP : Calc n s (fun i => ([] : Parts (V i))) := PT.const list.input .tip
  have init : Calc n s (fun i => Growth.empty (b i).vs) :=
    (start data.pool list).pair (nilG.pair (nilT.pair nilP))
  exact fuel.loop (f:=fun i => ((b i).atPrice (a i)).step) init r
    (fun i k h => stored (valid i) (pos i) (gen i) k h)
    (fun p _ _ ctx old => (data.pull p ctx).advance old)
end Offline2087.Program
