import Candidate.PrimeCausal
import Candidate.Scaling
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}
variable {job : Listing.Station Y0} {g0 : Enclose.Book} {l : List (Listing.Station Y0)}
    {parts : Y0 → List Y0} {x0 home : Y0} {tr : Listing.Trip Y0}

def quota (N B : Rat) := min (7/25*N) (max 0 B)
def pad (N B : Rat) := max 0 (B-7/25*N)
def due (enhance : Bool) (l : List (Listing.Station Y0)) (B : Rat) :=
  let N := sizeOfList l
  let b := quota N B
  if enhance then premium l b else nextBill false N b 0 (lead l)
def priceBound (enhance : Bool) (l : List (Listing.Station Y0)) (B : Rat) :=
  let N := sizeOfList l
  Deterministic.ledger enhance N B (lead l)

def process (g : Enclose.Book) (d : Space Y0) (pool : List Y0) (π : Y0 → Rat)
    (o : Y0) (l : List (Listing.Station Y0)) (x : Y0) (time B : Rat) (enhance : Bool) :=
  let b := quota (sizeOfList l) B
  let t := time+pad (sizeOfList l) B
  if enhance then boosted g d pool π o b l x t else walk g d pool π o l x t false b 0

theorem quota_sum (live : 0≤R) (b : Rat) : quota R b + pad R b=max 0 b := by
  unfold quota pad;grind

theorem quota_scaled (u : 0<R) (b : Rat) : quota R b/R=Deterministic.clamp (b/R) := by
  have e := Rat.div_mul_cancel (a:=b) (Rat.ne_of_gt u)
  have f : Deterministic.clamp (b/R)*R=quota R b := by
    have a : max 0 (b/R)*R=max 0 b := by
      by_cases q : 0≤b/R
      · have := Rat.mul_nonneg q (Rat.le_of_lt u)
        rw [show max 0 (b/R)=b/R by grind];grind
      · have := Rat.mul_le_mul_of_nonneg_right (show b/R≤0 by grind) (Rat.le_of_lt u)
        rw [show max 0 (b/R)=0 by grind];grind
    unfold Deterministic.clamp quota
    rw [Enclose.min_times _ _ (Rat.le_of_lt u),a,show (28:Rat)/100=7/25 by decide +kernel]
  rw [←f,Rat.mul_div_cancel (Rat.ne_of_gt u)]

omit [DecidableEq Y0] in
theorem cap_time (m : Admissible pool parts l) (B : Rat) : allowed l (quota (sizeOfList l) B) := by
  have := m.total
  unfold allowed quota;grind

omit [DecidableEq Y0] in
theorem basis_limited (m : Admissible pool parts l) : 0≤lead l ∧ lead l≤sizeOfList l := by
  induction l with
  | nil => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | cons a l ih =>
    have u := ih m.tail
    have z := m.tail.total
    have v := (m _ (.head _)).2
    rw [lead,size_cons,topBasis];split <;> grind

theorem exact_curve (p X : Rat) (u : p≤7/25) :
    loss 0 p X=curve p := by
  rw [loss,ite_eq_right (by decide : (0:Nat)≠5),agree (by grind)];grind

theorem actual_unit (enhance : Bool) (b X N : Rat) (pos : 0<N) :
    let charged := Deterministic.ledger enhance N b X
    max 0 b-charged-risk (quota N b) ≤
      if enhance then demand N (quota N b) X else nextBill false N (quota N b) 0 X := by
  have pay := quota_sum (Rat.le_of_lt pos) b
  have rem := Rat.div_mul_cancel (a:=quota N b) (Rat.ne_of_gt pos)
  have upper : quota N b/N≤7/25 := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [rem];unfold quota;grind
  have base := Rat.mul_le_mul_of_nonneg_left (benchmark (i:=0) (by decide)
    (quota N b/N) (0/N) (X/N)) (Rat.le_of_lt pos)
  rw [guarantee,show 0/N=0 by rw [Rat.div_def,Rat.zero_mul],Rat.mul_zero,exact_curve _ _ upper] at base
  dsimp only [Deterministic.ledger,unitPrice]
  rw [ite_eq_right (Rat.ne_of_gt pos),←quota_scaled pos]
  rw [show (28:Rat)/100=7/25 by decide +kernel]
  change max 0 b-(N*(if enhance then _ else _)+pad N b)-_≤_
  cases enhance
  · simp only [Bool.false_eq_true,ite_false]
    rw [first_charge,Listing.amount,ite_eq_right (Rat.ne_of_gt pos),ite_eq_right (by decide),
      ite_eq_left hold_positive,target,show 0/N=0 by rw [Rat.div_def,Rat.zero_mul]]
    grind
  · simp only [ite_true,demand,goal,exact_curve _ _ upper];grind

omit [DecidableEq Y0] in
theorem from_bill (m : Admissible pool parts l) (enhance : Bool) (B : Rat) :
    max 0 B-priceBound enhance l B-risk (quota (sizeOfList l) B)≤due enhance l B := by
  by_cases e : sizeOfList l=0
  · dsimp only [priceBound,due];rw [e,Deterministic.ledger,ite_eq_left rfl]
    cases enhance
    · simp only [Bool.false_eq_true,ite_false]
      rw [first_charge,Listing.amount,ite_eq_left rfl];grind
    · simp only [ite_true,premium,demand,e,Rat.zero_mul];grind
  · have h : 0<sizeOfList l := by have := m.total;grind
    have u := actual_unit enhance B (lead l) (sizeOfList l) h
    cases enhance <;> exact u

theorem on_route (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (m : Admissible pool parts l) (π : Y0 → Rat) (o x : Y0) (time B : Rat) (enhance : Bool) :
    PaidTrip d0 pool parts π o l x (time+pad (sizeOfList l) B) false (quota (sizeOfList l) B) 0
      (process g0 d0 pool π o l x time B enhance) (due enhance l B) := by
  have a := cap_time m B
  cases enhance
  · exact execution f strict m (compatible m a) π o x _ false
  · exact starts f strict m a π o x _

end OnlineRTSP.HeadRule

