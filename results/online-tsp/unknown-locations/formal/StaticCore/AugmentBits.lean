import StaticCore.FlowWalk
namespace OnlineRTSP.Bit
open Stack Stored Flow Network Join

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    (vs : List V) (p : Instance V E) (l : List E) (w : E → Nat) (a b : V)

def increment (x : FlowCut V E) : FlowCut V E :=
  match augment vs p l w a b x.flow with
  | .improve y => ⟨x.value+1,y,point a⟩
  | .finished c => ⟨x.value,x.flow,c⟩

theorem exhaust_succ (k : Nat) (f : Current E) (d : Nat) :
    exhaust vs p l w a b (k+1) f d =
      increment vs p l w a b (exhaust vs p l w a b k f d) := by
  induction k generalizing f d with
  | zero =>
    rw [exhaust,exhaust,increment]
    cases augment vs p l w a b f <;> rfl
  | succ k ih =>
    rw [exhaust,exhaust]
    cases h : augment vs p l w a b f with
    | improve y => exact ih _ _
    | finished c =>
      simp only [increment,h]

def volumeCost (x : FlowCut V E) (cap : Nat) :=
  FlowCost x.flow cap ∧ digits x.value ≤ cap

theorem increase_width (x : FlowCut V E) {cap : Nat} (h : volumeCost x cap) :
    volumeCost (increment vs p l w a b x) (cap+2*vs.length+2) := by
  have z := sweep_size p l w x.flow (m:=beginSearch x.flow a) (b:=cap) (fun _ => h.1) vs.length
  unfold increment augment
  by_cases taken : (sweep p l w x.flow vs.length (beginSearch x.flow a)).seen b=true <;>
    simp only [taken, ite_true]
  · have u := digits_pair x.value 1
    have h1 : digits 1=1 := rfl
    have := h.2
    exact ⟨⟨fun i => Nat.le_trans ((z b).value i) (Nat.le_add_right ..)⟩,
      by dsimp only;omega⟩
  · exact ⟨⟨fun i => Nat.le_trans (h.1.value i) (by omega)⟩,Nat.le_trans h.2 (by omega)⟩

theorem exhaust_width (f : Current E) (d cap : Nat) (hf : FlowCost f cap) (hd : digits d ≤ cap)
    (k : Nat) : volumeCost (exhaust vs p l w a b k f d) (cap+k*(2*vs.length+2)) := by
  induction k with
  | zero => rw [exhaust,Nat.zero_mul,Nat.add_zero];exact ⟨hf,hd⟩
  | succ k ih =>
    rw [exhaust_succ,Nat.succ_mul,←Nat.add_assoc,←Nat.add_assoc]
    exact increase_width vs p l w a b _ ih

omit [DecidableEq V] [DecidableEq E] in
theorem double_bound (n : Nat) : digits (2*n) ≤ digits n+2 := by
  have := digits_prod 2 n;have o : digits 2=2 := rfl;omega

omit [DecidableEq E] in
theorem double_flow {f : Current E} {k : Nat} (u : FlowCost f k) :
    FlowCost (growFlow f) (k+2) := by
  constructor;intro i;rw [growFlow,Int.natAbs_mul]
  exact Nat.le_trans (double_bound _) (Nat.add_le_add (u.value i) (Nat.le_refl _))

def liftingCap (v e k : Nat) := 1+k*(2+(e+1)*(2*v+2))

theorem lift_width (k : Nat) :
    volumeCost (liftAll vs p l a b k w) (liftingCap vs.length l.length k) := by
  induction k generalizing w with
  | zero =>
    rw [liftAll,liftingCap,Nat.zero_mul,Nat.add_zero]
    exact ⟨⟨fun _ => Nat.le_refl _⟩,Nat.le_refl _⟩
  | succ k ih =>
    have h := ih (Flow.reduce w)
    rw [liftAll]
    let z := liftAll vs p l a b k (Flow.reduce w)
    have t := exhaust_width vs p l w a b _ _ _ (double_flow h.1)
      (Nat.le_trans (double_bound z.value) (Nat.add_le_add h.2 (Nat.le_refl _))) (l.length+1)
    unfold liftingCap at t ⊢
    rw [Nat.succ_mul k];simp only [Nat.add_assoc] at t ⊢
    exact t

variable [Codec E] [Codec V]

def cutTable (l : List E) (x : FlowCut V E) :=
  (x.value,save l x.flow,save vs x.cut)

def measureCut (v e k : Nat) := (4*k+1)+(footprint e (4*k+5)+footprint v 3+1)+1

omit [DecidableEq V] [DecidableEq E] in
theorem cut_width (x : FlowCut V E) {cap k : Nat} (u : volumeCost x cap) (le : cap ≤ k) :
    width (cutTable vs l x) ≤ measureCut (width vs) (width l) k := by
  rw [cutTable,width_pair,width_pair,measureCut]
  have t := u.2
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans (width_nat _).2 (by omega))
    (Nat.add_le_add (Nat.add_le_add (Nat.le_trans (current_size u.1 l)
      (footprint_mono (Nat.le_refl _) (by omega)))
      (saved_width (Nat.le_refl _) (fun _ _ => width_bool _))) (Nat.le_refl _))) (Nat.le_refl _)

end OnlineRTSP.Bit
