import StaticCore.Reachable

namespace OnlineRTSP.Flow
open Join Network
variable {V E : Type}

def reduce (w : E → Nat) := fun e => w e/2
def growFlow (f : Current E) := fun e => 2*f e

variable {p : Instance V E} {l : List E} {w : E → Nat}
    {a b : V} {q : FlowCut V E} {vs : List V}

theorem doubled_fit (h : Solved p l (reduce w) a b q) :
    fits p l w a b (growFlow q.flow) (2*q.value) := by
  constructor
  · intro e m
    have ⟨x,y⟩ := h.valid.1 e m
    unfold reduce at x y
    unfold growFlow;omega
  · intro c
    have eq : net p l (growFlow q.flow) c=2*net p l q.flow c := by
      unfold net
      rw [←sum_left]
      apply sumOn_congr;intro i _
      simp only [growFlow,Rat.intCast_mul,Rat.intCast_ofNat];grind
    rw [eq,h.valid.2,Rat.natCast_mul,Rat.natCast_ofNat];grind

theorem bit_gap (p : Instance V E) (l : List E) (w : E → Nat) (z : Mask V) :
    Cut.cost p l (cents w) z ≤ 2*Cut.cost p l (cents (reduce w)) z + l.length := by
  have h (i : E) : edgeOut p w z i ≤ 2*edgeOut p (reduce w) z i+1 := by
    have e := Rat.natCast_le_natCast.mpr (show w i ≤ 2*(w i/2)+1 by omega)
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at e
    unfold edgeOut chooseOn cents reduce
    split <;> grind
  have u := sumOn_mono l (fun i _ => h i)
  rw [sumOn_add,sum_left,sumOn_constant,Rat.mul_one] at u
  exact u

variable [DecidableEq V]
theorem zero_max (p : Instance V E) (w : E → Nat) (l : List E)
    (h : ∀ i ∈ l, w i=0) (ne : a≠b) :
    Solved p l w a b ⟨0,fun _ => 0,point a⟩ := by
  have eq (i) (m : i ∈ l) : edgeOut p w (point a) i=0 := by
    simp [edgeOut,chooseOn,cents,h i m]
  refine ⟨⟨?_,?_⟩,⟨by simp [point],by simp [point,Ne.symm ne]⟩,?_⟩
  · intro i m
    change -(w i:Int) ≤ 0 ∧ (0:Int) ≤ w i
    omega
  · intro c
    change sumOn l (fun i => ((0:Int):Rat)*drop c (p.ends i).1 (p.ends i).2) = (0:Rat)*_
    simp only [Rat.intCast_zero,Rat.zero_mul,all_zero]
  · change (0:Rat)=sumOn l (edgeOut p w (point a))
    rw [sumOn_congr (g:=fun _ => 0) l eq,all_zero]

variable [DecidableEq E]

def liftAll (vs : List V) (p : Instance V E) (l : List E) (a b : V) :
    Nat → (E → Nat) → FlowCut V E
  | 0,_ => ⟨0,fun _ => 0,point a⟩
  | k+1,w =>
    let q := liftAll vs p l a b k (reduce w)
    exhaust vs p l w a b (l.length+1) (growFlow q.flow) (2*q.value)

theorem bit_lift (all : ∀ v, v ∈ vs) (nd : l.Nodup)
    (ne : a≠b) (k : Nat) (h : ∀ i ∈ l, w i < 2^k) :
    Solved p l w a b (liftAll vs p l a b k w) := by
  induction k generalizing w with
  | zero => exact zero_max p w l (fun i m => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h i m))) ne
  | succ k ih =>
    have u : ∀ i ∈ l, reduce w i < 2^k := by
      intro i m
      have x := h i m
      rw [Nat.pow_succ] at x
      unfold reduce;omega
    have last := ih u
    have gap := bit_gap p l w (liftAll vs p l a b k (reduce w)).cut
    rw [←last.equality] at gap
    rw [liftAll]
    refine exhaust_correct all nd (doubled_fit last) last.sides ?_
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind

def bitMax (vs : List V) (p : Instance V E) (l : List E) (w : E → Nat) (a b : V) :=
  liftAll vs p l a b (digits (totalBits w l)) w

theorem bit_maximum (all : ∀ v, v ∈ vs) (nd : l.Nodup)
    (ne : a≠b) :
    Solved p l w a b (bitMax vs p l w a b) := by
  apply bit_lift all nd ne
  intro i m
  have u := totalBits_dominates w m
  apply Nat.lt_of_le_of_lt u
  by_cases e : totalBits w l=0
  · rw [e];exact Nat.pow_pos (by decide)
  · exact (Nat.log2_lt e).mp (by unfold digits;omega)

theorem capacity_finder (all : ∀ v, v ∈ vs) (nd : l.Nodup) :
    Cut.Finds (Cut.cost p l (cents w)) (fun a b => (bitMax vs p l w a b).cut) := by
  intro a b ne
  have t := bit_maximum (w:=w) (p:=p) all nd ne
  exact ⟨t.sides.1,t.sides.2,fun z u v => t.minimum z ⟨u,v⟩⟩

end OnlineRTSP.Flow
