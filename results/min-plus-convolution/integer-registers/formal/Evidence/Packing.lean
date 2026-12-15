import Evidence.Width
namespace Evidence.Band
open RealT4 RealT4.AP
noncomputable section

abbrev Wide := (ℕ → ℤ) → ℕ → ℤ
def Linear (s : ℕ) (M : Matrix) (F : Wide) :=
  ∀ x i, i < s → F x i = ∑ j ∈ Finset.range s, M i j * x j

def weights (s D k : ℕ) (M : Matrix) (i v : ℕ) :=
  ∑ b ∈ Finset.range s, M i b * (2:ℤ)^(k*(b*D+v))

def column (s D k : ℕ) (r : ℕ → ℕ) (M : Matrix) (Z : List Query) (j : ℕ) :=
  total Z fun z => if z.2.1=j then weights s D k M (r z.1) (slotOf D z) else 0

def byKey (Y : List Right) (W : ℕ → ℤ) (a : ℕ) :=
  total Y fun y => if y.1=a then W y.2.1 else 0

def byRow (X : List Left) (r : ℕ → ℕ) (V : ℕ → ℤ) (i : ℕ) :=
  total X fun x => if r x.1=i then V x.2.1 else 0

theorem linearSum {s : ℕ} {M : Matrix} {F : Wide} (hl : Linear s M F)
    (r : ℕ → ℕ) (X : List Left) (V : ℕ → ℤ) (a : ℕ) (ha : a < s) :
    F (byRow X r V) a =
    total X fun x => if r x.1 < s then M a (r x.1) * V x.2.1 else 0 := by
  rw [hl _ _ ha]
  unfold byRow
  simp only [totalLeft]
  rw [sumTotal]
  apply total_congr
  intro x _
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_range]

theorem productTerm (s D k : ℕ) (M : Matrix) (i j v a : ℕ) :
    (2:ℤ)^(k*D*a) * (M a i * weights s D k M j v) =
      ∑ b ∈ Finset.range s,
        (2:ℤ)^(k*((a+b)*D+v)) * M a i * M j b := by
  unfold weights
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [show k*((a+b)*D+v)=k*D*a+k*(b*D+v) by ring,pow_add]; ring

theorem pack_eq {s : ℕ} {M : Matrix} {F : Wide} (hl : Linear s M F)
    (D k : ℕ) (r : ℕ → ℕ) (X : List Left) (Y : List Right) (Z : List Query)
    (hv : ∀ z ∈ Z, slotOf D z < D) :
    Register.horner (k*D) (F (byRow X r (byKey Y (column s D k r M Z)))) s =
      weigh (2*s*D) (fun e => (2:ℤ)^(k*e)) (digit s D r M X Y Z) := by
  rw [moment _ _ _ _ _ hv,Register.horner_eq]
  have ext : ∀ a ∈ Finset.range s,
      (2:ℤ)^(k*D*a) * F (byRow X r (byKey Y (column s D k r M Z))) a =
      total X (fun x => total Y (fun y => total Z (fun z =>
        if edge s r x y z then
          ∑ b ∈ Finset.range s, (2:ℤ)^(k*((a+b)*D+slotOf D z)) * M a (r x.1) * M (r z.1) b
        else 0))) := by
    intro a ha
    rw [linearSum hl r X _ a (Finset.mem_range.mp ha),totalLeft]
    apply total_congr; intro x _
    by_cases hi : r x.1 < s
    · rw [ite_eq_left hi,byKey,totalLeft,totalLeft]
      apply total_congr; intro y _
      by_cases hy : y.1=x.2.1
      · rw [ite_eq_left hy,column,totalLeft,totalLeft]
        apply total_congr; intro z _
        by_cases hz : z.2.1=y.2.1
        · have he : edge s r x y z = true := decide_eq_true ⟨hi,hy.symm,hz.symm⟩
          rw [ite_eq_left hz,ite_eq_left he]
          exact productTerm _ _ _ _ _ _ _ _
        · simp [edge,Ne.symm hz,hz]
      · rw [ite_eq_right hy,mul_zero,mul_zero]
        exact (total_zero (fun z _ => by simp [edge,Ne.symm hy])).symm
    · rw [ite_eq_right hi,mul_zero]
      exact (total_zero (fun y _ => total_zero (fun z _ => by simp [edge,hi]))).symm
  rw [Finset.sum_congr rfl ext,sumTotal]
  apply total_congr; intro x _
  rw [sumTotal]
  apply total_congr; intro y _
  rw [sumTotal]
  apply total_congr; intro z _
  by_cases h : edge s r x y z = true <;> simp [h]

end
end Evidence.Band
