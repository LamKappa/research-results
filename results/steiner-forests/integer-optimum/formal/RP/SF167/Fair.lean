import RP.SF167.Cuts
/-! Fair linear masks expose every nonzero user row exactly half the time. -/
namespace R67
noncomputable section
open Finset
abbrev Mask (D : Type) := D → Bit
structure Mass (Ω : Type) [Fintype Ω] where
  w : Ω → ℚ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
namespace Mass
variable {Ω : Type} [Fintype Ω] (m : Mass Ω)
def avg (f : Ω → ℚ) : ℚ := ∑ i, m.w i * f i
def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Mass Ω where
  w _ := 1 / (Fintype.card Ω:ℚ)
  nn _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by positivity)
theorem const (x : ℚ) : m.avg (fun _ => x) = x := by
  unfold avg
  rw [← sum_mul,m.total,one_mul]
theorem mono {f g : Ω → ℚ} (h : ∀ i, f i ≤ g i) : m.avg f ≤ m.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (m.nn i)
theorem add (f g : Ω → ℚ) :
    m.avg (fun i => f i + g i) = m.avg f + m.avg g := by
  simp only [avg,mul_add,sum_add_distrib]
theorem sub (f g : Ω → ℚ) :
    m.avg (fun i => f i - g i) = m.avg f - m.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]
theorem scale (a : ℚ) (f : Ω → ℚ) :
    m.avg (fun i => a * f i) = a * m.avg f := by
  simp only [avg,mul_sum,mul_left_comm a]
theorem sums {ι : Type} (S : Finset ι) (f : Ω → ι → ℚ) :
    m.avg (fun i => ∑ j ∈ S, f i j) = ∑ j ∈ S, m.avg (fun i => f i j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
theorem swap {Ξ : Type} [Fintype Ξ] (s : Mass Ξ) (f : Ω → Ξ → ℚ) :
    m.avg (fun i => s.avg (f i)) = s.avg (fun j => m.avg (fun i => f i j)) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring
theorem lower {f : Ω → ℚ} {a : ℚ} (h : ∀ i, a ≤ f i) : a ≤ m.avg f :=
  (m.const _).symm.trans_le (m.mono h)
theorem pick (f : Ω → ℚ) : ∃ i, 0 < m.w i ∧ f i ≤ m.avg f := by
  have ex : ∃ i, 0 < m.w i := by
    by_contra! hn
    have ht := sum_nonpos (s:=univ) (fun i _ => hn i)
    linarith only [ht,m.total]
  obtain ⟨x,hx⟩ := ex
  by_contra! h
  have hb : 0 < ∑ i, m.w i*(f i - m.avg f) := by
    apply sum_pos'
    · intro i _
      rcases (m.nn i).eq_or_lt with e|e
      · rw [← e,zero_mul]
      · exact (mul_pos e (sub_pos.mpr (h i e))).le
    · exact ⟨x,mem_univ _,mul_pos hx (sub_pos.mpr (h x hx))⟩
  change 0 < m.avg (fun i => f i - m.avg f) at hb
  rw [m.sub,m.const,sub_self] at hb
  exact (lt_irrefl _ hb)
end Mass
def oneBit (x : Bit) : ℚ := if x=0 then 0 else 1
theorem bit_unit (x : Bit) : oneBit x + oneBit (x+1) = 1 := by
  have h : (1:Bit)+1=0 := by decide
  rcases bit_cases x with rfl | rfl <;> simp [oneBit,h]

variable {D : Type} [Fintype D] [DecidableEq D]
def fair (D : Type) [Fintype D] [DecidableEq D] := Mass.uniform (Mask D)
def oddVal (s b : Mask D) := oneBit (pair s b)
theorem fair_row {s : Mask D} (h : s ≠ 0) : (fair D).avg (oddVal s) = 1/2 := by
  obtain ⟨i,hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  have hs := (bit_cases _).resolve_left hi
  let t : Mask D := fun j => if j=i then 1 else 0
  let e := Equiv.addRight t
  have hp : pair s t = 1 := by simp [t,pair,hs]
  have hb : ∀ b, oddVal s b + oddVal s (e b) = 1 := by
    intro b
    have h1 : pair s (e b) = pair s b + 1 := by
      change pair s (b+t) = _
      rw [← hp]
      simp [pair,mul_add,sum_add_distrib]
    unfold oddVal
    rw [h1,bit_unit]
  have ha : (fair D).avg (oddVal s) = (fair D).avg (fun b => oddVal s (e b)) := by
    unfold Mass.avg
    exact Fintype.sum_equiv e.symm _ _ (fun i => by simp [fair,Mass.uniform])
  have hc : (fair D).avg (fun b => oddVal s b + oddVal s (e b)) = 1 := by
    simp only [hb]
    exact Mass.const _ _
  rw [Mass.add] at hc
  linarith

end
end R67
