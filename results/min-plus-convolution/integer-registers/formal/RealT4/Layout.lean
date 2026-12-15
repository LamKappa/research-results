import RealT4.CodeHeap
import RealT4.Prepared

namespace RealT4.Machine

variable [Fmt X] [Fmt Y] {M : ℕ}

@[simp] theorem ok_nat (x : ℕ) : InputOK M x ↔ x ≤ M := Iff.rfl
@[simp] theorem ok_int (x : ℤ) : InputOK M x ↔ x.natAbs ≤ M := Iff.rfl
@[simp] theorem ok_real (x : ℝ) : InputOK M x := trivial
@[simp] theorem ok_bool (x : Bool) : InputOK M x := trivial
@[simp] theorem ok_pair (z : X × Y) :
    InputOK M z ↔ InputOK M z.1 ∧ InputOK M z.2 := Iff.rfl
@[simp] theorem ok_list (xs : List X) :
    InputOK M xs ↔ ∀ x ∈ xs, InputOK M x := by
  induction xs with
  | nil => simp; trivial
  | cons x xs ih =>
    change InputOK M x ∧ InputOK M xs ↔ _
    simp [ih]
@[simp] theorem cells_nat (x : ℕ) : cells x = 1 := rfl
@[simp] theorem cells_int (x : ℤ) : cells x = 1 := rfl
@[simp] theorem cells_real (x : ℝ) : cells x = 1 := rfl
@[simp] theorem cells_bool (x : Bool) : cells x = 1 := rfl
@[simp] theorem cells_pair (z : X × Y) : cells z = cells z.1 + cells z.2 + 1 := rfl

theorem cells_list (xs : List X) {c : ℕ} (h : ∀ x ∈ xs, cells x = c) :
    cells xs = 1+xs.length*(c+1) := by
  induction xs with
  | nil => change 1=_; simp
  | cons x xs ih =>
    change cells x + cells xs + 1 = _
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy])),List.length_cons,Nat.succ_mul]
    omega

end RealT4.Machine

namespace RealT4.AP
open RealT4.Machine

variable {M h A D K b W : ℕ} {X : List Left} {Y : List Right} {Q : List Query}

theorem Ready.input_ok (s : Ready M h A D K b W X Y Q) (hD : D ≤ M) (hK : K ≤ M) (δ : ℝ) :
    InputOK M (instanceIn h (b+1) A D K δ Q Y X) := by
  have hA : A ≤ M := by
    have hl := Nat.le_mul_of_pos_right (2*A) s.pd
    have hr := Nat.le_mul_of_pos_right (2*A*D) s.pk
    have := s.span
    omega
  simp only [instanceIn,ok_pair,ok_nat,ok_real,ok_int,ok_list]
  refine ⟨⟨⟨s.depth,s.bsize,s.span⟩,⟨hD,hK⟩,trivial⟩,?_,?_,?_⟩
  · intro q hq
    exact ⟨(s.qp q hq).1.le.trans hA,s.ql q hq,(s.qp q hq).2.le.trans hD⟩
  · intro y hy
    exact ⟨(s.yl y hy).1,(s.yl y hy).2.1,(s.yl y hy).2.2.trans s.sw⟩
  · intro x hx
    exact ⟨(s.xp x hx).1.le.trans hA,(s.xl x hx).1,(s.xp x hx).2.le.trans hK,
      (s.xl x hx).2.trans s.sw⟩

theorem prepared_cells (h k A D K : ℕ) (δ : ℝ) (Q : List Query) (Y : List Right)
    (X : List Left) :
    cells (instanceIn h k A D K δ Q Y X) = 17 + 6*Q.length + 6*Y.length + 8*X.length := by
  simp only [instanceIn,cells_pair,cells_nat,cells_real,
    cells_list Q (c:=5) (by intros; simp),cells_list Y (c:=5) (by intros; simp),
    cells_list X (c:=7) (by intros; simp)]
  omega

theorem Ready.storage (s : Ready M h A D K b W X Y Q) (hD : D ≤ M) (hK : K ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    InputOK M (getAll K X Y Q) ∧ ∃ H, Sound M H ∧ Has H (pack (getAll K X Y Q)) ∧
      H.next ≤ 17 + 6*Q.length + 6*Y.length + 8*X.length +
        2000*((2*A*D*K)+Q.length+K*Q.length+Y.length+X.length+1)*(h+b+2) := by
  obtain ⟨_,ok,_,H,_,_,_,hs,_,hy,hc⟩ :=
    (prepared_group s hδ hK).1.storage_bound (s.input_ok hD hK δ)
  rw [prepared_cells] at hc
  exact ⟨ok,H,hs,hy,hc⟩

end RealT4.AP
