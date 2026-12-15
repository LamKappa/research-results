import Evidence.Columns
import Evidence.Register
import Evidence.FieldImport

/-! Ghost coefficients of the packed register, with finite support.
The only use of the expanded record triples is in the proof. -/
namespace Evidence.Band
open RealT4 RealT4.AP
variable {R : Type} [CommRing R] {α : Type}

def weigh (l : ℕ) (w : ℕ → R) (c : ℕ → ℤ) :=
  ∑ e ∈ Finset.range l, w e * (c e : R)

theorem weigh_unit (l : ℕ) (w : ℕ → R) (e : ℕ) (z : ℤ) (he : e < l) :
    weigh l w (Lane.atom e z) = w e * (z:R) := by
  simp [weigh,Lane.atom,mul_ite,Finset.sum_ite_eq,Finset.mem_range.mpr he]

theorem weigh_total (l : ℕ) (w : ℕ → R) (xs : List α) (v : α → ℕ → ℤ) :
    weigh l w (fun e => total xs (fun x => v x e)) =
    total xs (fun x => weigh l w (v x)) := by
  induction xs with
  | nil => simp [weigh]
  | cons a l ih =>
    simp only [total_cons]
    rw [← ih]
    simp only [weigh,Int.cast_add,mul_add,Finset.sum_add_distrib]

theorem weigh_range (l : ℕ) (w : ℕ → R) (s : ℕ) (v : ℕ → ℕ → ℤ) :
    weigh l w (fun e => ∑ i ∈ Finset.range s, v i e) =
      ∑ i ∈ Finset.range s, weigh l w (v i) := by
  unfold weigh
  simp only [Int.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem totalLeft (xs : List α) (v : α → R) (w : R) :
    w * total xs v = total xs (fun x => w * v x) :=
  (List.sum_map_mul_left _ _ _).symm

theorem totalRight (xs : List α) (v : α → R) (w : R) :
    total xs v * w = total xs (fun x => v x * w) :=
  (List.sum_map_mul_right _ _ _).symm

theorem sumTotal (xs : List α) (v : ℕ → α → R) (s : ℕ) :
    (∑ i ∈ Finset.range s, total xs (v i)) =
      total xs (fun x => ∑ i ∈ Finset.range s, v i x) := by
  induction xs with
  | nil => simp
  | cons a l ih => simp only [total_cons,Finset.sum_add_distrib,ih]

theorem totalCast (xs : List α) (v : α → ℤ) :
    ((total xs v : ℤ) : R) = total xs (fun x => (v x:R)) := by
  induction xs <;> simp_all

theorem weigh_real (k l : ℕ) (c : ℕ → ℤ) :
    weigh l (fun e => (2:ℝ)^(k*e)) c = Lane.atScale k l c := by
  induction l with
  | zero => simp [weigh,Lane.atScale,Lane.tape,val]
  | succ l ih =>
    rw [Lane.step,← ih,weigh,weigh,Finset.sum_range_succ]; ring

abbrev Matrix := ℕ → ℕ → ℤ

def edge (s : ℕ) (r : ℕ → ℕ) (x : Left) (y : Right) (z : Query) :=
  decide (r x.1 < s ∧ x.2.1=y.1 ∧ y.2.1=z.2.1)

def digit (s D : ℕ) (r : ℕ → ℕ) (M : Matrix)
    (X : List Left) (Y : List Right) (Z : List Query) (e : ℕ) : ℤ :=
  total X fun x => total Y fun y => total Z fun z =>
    if edge s r x y z then
      ∑ a ∈ Finset.range s, ∑ b ∈ Finset.range s,
        Lane.atom ((a+b)*D+slotOf D z) (M a (r x.1) * M (r z.1) b) e
    else 0

theorem moment {s D : ℕ} (r : ℕ → ℕ) (M : Matrix) (X : List Left) (Y : List Right)
    (Z : List Query) (hv : ∀ z ∈ Z, slotOf D z < D) (w : ℕ → R) :
    weigh (2*s*D) w (digit s D r M X Y Z) =
    total X fun x => total Y fun y => total Z fun z =>
      if edge s r x y z then
        ∑ a ∈ Finset.range s, ∑ b ∈ Finset.range s,
          w ((a+b)*D+slotOf D z) * (M a (r x.1) : R) * (M (r z.1) b : R)
      else 0 := by
  unfold digit
  rw [weigh_total]
  apply total_congr; intro x _
  rw [weigh_total]
  apply total_congr; intro y _
  rw [weigh_total]
  apply total_congr; intro z hz
  by_cases he : edge s r x y z = true
  · simp only [he,ite_true]
    rw [weigh_range]
    apply Finset.sum_congr rfl; intro a ha
    rw [weigh_range]
    apply Finset.sum_congr rfl; intro b hb
    have hl : a+b < 2*s := by
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    have hi := Nat.mul_le_mul_right D hl
    rw [Nat.succ_mul] at hi
    rw [weigh_unit _ _ _ _ (by have := hv z hz; omega),Int.cast_mul,mul_assoc]
  · simp [he,weigh]

end Evidence.Band
