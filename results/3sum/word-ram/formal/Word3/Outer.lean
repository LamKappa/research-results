import Word3.Frequency

/-! The last coordinate is never added to the shared matrix index.
It is transformed on its own and evaluated one frequency at a time. -/
noncomputable section
namespace Word3.Outer
open Transform Contraction Banks
open scoped Classical

abbrev Key (A B X S D : Type) := A × B × X × S × D × D × D

variable {A B C H X S D Y Z : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype S] [Fintype D]
  [DecidableEq S] [DecidableEq D] [Fintype Y] [Fintype Z] [DecidableEq Y]
  {tail : Y → Y → Y}

def term (plus : D → D → D) (merge : S → S → S) (T : Aux H C A B S D)
    (p : X → S) (h : H) (o : C) (q : S) (i : Key A B X S D) : ℚ :=
  let (a,b,x,s,r,u,v) := i
  if merge s (p x) = q ∧ plus u v = r then T h o a b s r else 0

def useLeft (x : H → A → D → ℚ) (h : H) (i : Key A B X S D) :=
  x h i.1 i.2.2.2.2.2.1
def useRight (y : B → X → D → ℚ) (i : Key A B X S D) :=
  y i.2.1 i.2.2.1 i.2.2.2.2.2.2

theorem linear (plus : D → D → D) (merge : S → S → S) (T : Aux H C A B S D)
    (x : H → A → D → ℚ) (y : B → X → D → ℚ)
    (p : X → S) (h : H) (o : C) (q : S) :
    merged plus merge T x y p h o q =
      ∑ i, term plus merge T p h o q i * (useLeft x h i * useRight y i) := by
  simp only [Fintype.sum_prod_type,merged,request,ordinary,term,useLeft,useRight]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : merge s (p i) = q
  · simp [hs,Finset.mul_sum,mul_ite,ite_mul]
  · simp [hs]

abbrev Lhs (H A D Y : Type) := H → A → D → Y → ℤ
abbrev Rhs (B X D Y : Type) := B → X → D → Y → ℤ

def xAt (x : Lhs H A D Y) (h : H) (i : Key A B X S D) := x h i.1 i.2.2.2.2.2.1
def yAt (y : Rhs B X D Y) (i : Key A B X S D) := y i.2.1 i.2.2.1 i.2.2.2.2.2.2

def full (plus : D → D → D) (merge : S → S → S) (tail : Y → Y → Y) (T : Aux H C A B S D)
    (x : Lhs H A D Y) (y : Rhs B X D Y)
    (p : X → S) (h : H) (o : C) (q : S) (w : Y) :=
  ∑ i, term plus merge T p h o q i *
    ordinary tail (fun u => xAt x h i u) (fun v => yAt y i v) w

theorem tail_law {U : Kernel Y Z tail} (M : Map U)
    (plus : D → D → D) (merge : S → S → S) (T : Aux H C A B S D)
    (x : Lhs H A D Y) (y : Rhs B X D Y)
    (p : X → S) (h : H) (o : C) (q : S) (w : Y) :
    (∑ z, merged plus merge T (fun i j r => fwd M (x i j r) z)
      (fun i j r => fwd M (y i j r) z) p h o q * U.out w z) =
      full plus merge tail T x y p h o q w := by
  simp only [linear, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [useLeft,useRight,fwd_val,mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [← mul_assoc]
  exact ordinary_eq U _ _ _

end Word3.Outer
