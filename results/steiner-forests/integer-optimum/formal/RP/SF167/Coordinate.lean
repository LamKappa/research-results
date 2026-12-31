import RP.SF167.Codec
import RP.SF167.Constants

/-! Deterministic coordinate rounding of a public multi-affine potential.
The callback is evaluated only on the input table. -/
namespace R67
open Finset
noncomputable section
open scoped Classical
variable {I A : Type} [DecidableEq I]

def multi (f : (I → ℚ) → ℚ) : Prop :=
  ∀ z i, f z = (1-z i)*f (Function.update z i 0) + z i*f (Function.update z i 1)

theorem flat_multi (c : ℚ) : multi (I:=I) (fun _ => c) := by intro z i; ring

theorem linear_multi (i : I) : multi (I:=I) (fun z => z i) := by
  intro z j
  by_cases h : i=j
  · simp [h]
  simp only [Function.update_of_ne h]; ring

theorem product_multi (a : ℚ) (i j : I) (h : i = j → a = 0) :
    multi (I:=I) (fun z => a*z i*z j) := by
  intro z k
  by_cases h1 : i=k
  · by_cases h2 : j=k
    · simp [h (h1.trans h2.symm)]
    · simp only [h1,Function.update_self,Function.update_of_ne h2]; ring
  by_cases h2 : j=k
  · simp only [h2,Function.update_self,Function.update_of_ne h1]; ring
  simp only [Function.update_of_ne h1,Function.update_of_ne h2]; ring

theorem multi.add {f g : (I → ℚ) → ℚ} (hf : multi f) (hg : multi g) :
    multi (fun z => f z + g z) := by
  intro z i
  linarith only [hf z i,hg z i]

theorem multi.const_mul {f : (I → ℚ) → ℚ} (hf : multi f) (a : ℚ) :
    multi (fun z => a*f z) := by
  intro z i
  dsimp only
  rw [hf z i]; ring

theorem multi.sum {S : Finset A} {f : (I → ℚ) → A → ℚ}
    (hf : ∀ a ∈ S, multi (fun z => f z a)) :
    multi (fun z => ∑ a ∈ S, f z a) := by
  intro z i
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun a ha => hf a ha z i

def volatility (A : Finset I) (target scale : ℚ) (z : I → ℚ) : ℚ :=
  (target - scale*(∑ i ∈ A, z i))^2 +
    scale^2*(∑ i ∈ A, z i*(1-z i))

theorem volatility_multi (A : Finset I) (target scale : ℚ) :
    multi (volatility A target scale) := by
  intro z i
  have fixed (S : Finset I) (h : i ∉ S) (y : ℚ) :
      ∑ j ∈ S, Function.update z i y j = ∑ j ∈ S, z j := by
    apply sum_congr rfl
    exact fun j hj => Function.update_of_ne (show j ≠ i from fun e => h (e ▸ hj)) _ _
  have fixed' (S : Finset I) (h : i ∉ S) (y : ℚ) :
      ∑ j ∈ S, Function.update z i y j * (1-Function.update z i y j) =
        ∑ j ∈ S, z j*(1-z j) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun e => h (e ▸ hj))]
  unfold volatility
  by_cases hi : i ∈ A
  · rw [← add_sum_erase A z hi,
        ← add_sum_erase A (fun j => z j*(1-z j)) hi,
        ← add_sum_erase A (Function.update z i 0) hi,
        ← add_sum_erase A (Function.update z i 1) hi,
        ← add_sum_erase A (fun j => Function.update z i 0 j*(1-Function.update z i 0 j)) hi,
        ← add_sum_erase A (fun j => Function.update z i 1 j*(1-Function.update z i 1 j)) hi]
    simp only [Function.update_self, fixed _ (notMem_erase i A), fixed' _ (notMem_erase i A)]
    ring
  · rw [fixed A hi,fixed' A hi,fixed A hi,fixed' A hi]
    ring

def pin (f : (I → ℚ) → ℚ) (z : I → ℚ) (i : I) :=
  if f (Function.update z i 0) ≤ f (Function.update z i 1)
    then Function.update z i 0 else Function.update z i 1

def inCube (z : I → ℚ) := ∀ i, 0 ≤ z i ∧ z i ≤ 1
def corner (z : I → ℚ) := ∀ i, z i=0 ∨ z i=1

theorem pin_gain {f : (I → ℚ) → ℚ} (hf : multi f) {z : I → ℚ} (hz : inCube z) (i : I) :
    f (pin f z i) ≤ f z := by
  obtain ⟨h1,h2⟩ := hz i
  unfold pin
  split
  next h => linarith only [hf z i,mul_le_mul_of_nonneg_left h h1]
  next h => linarith only [hf z i,mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr h2)]

def corners (f : (I → ℚ) → ℚ) : List I → (I → ℚ) → I → ℚ
  | [], z => z
  | i::is, z => corners f is (pin f z i)

theorem corners_spec {f : (I → ℚ) → ℚ} (hf : multi f) (l : List I)
    {z : I → ℚ} (hz : inCube z) :
    f (corners f l z) ≤ f z ∧
    ∀ i, i ∈ l ∨ z i=0 ∨ z i=1 → corners f l z i=0 ∨ corners f l z i=1 := by
  induction l generalizing z with
  | nil => simp [corners]
  | cons i is ih =>
    have hp : inCube (pin f z i) := by
      intro k
      unfold pin
      by_cases he : k=i
      · split <;> simp [he]
      · split <;> simpa [he] using hz k
    obtain ⟨hb,hh⟩ := ih hp
    rw [corners]
    refine ⟨hb.trans (pin_gain hf hz i),?_⟩
    intro k hk
    apply hh
    by_cases he : k=i
    · unfold pin; split <;> simp [he]
    · unfold pin
      simp only [List.mem_cons,he,false_or] at hk
      split <;> simpa [he] using hk

variable [Fintype I] [QCode I]
def roundPublic (f : (I → ℚ) → ℚ) (z : I → ℚ) := corners f univ.serial z
theorem roundPublic_spec {f : (I → ℚ) → ℚ} (hf : multi f)
    {z : I → ℚ} (hz : inCube z) :
    f (roundPublic f z) ≤ f z ∧ corner (roundPublic f z) := by
  obtain ⟨hb,hh⟩ := corners_spec hf univ.serial hz
  exact ⟨hb,fun i => hh i (.inl (by simp))⟩

end
end R67
