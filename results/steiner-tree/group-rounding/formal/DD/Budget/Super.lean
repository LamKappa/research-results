import DD.Budget.Average
/-! Positive association upgrades to the supermodular comparison for an
arbitrary pair of real-valued monotone functions on the finite mask space.
We peel off the largest value of one coordinate, with no support grid. -/
namespace DD.Budget

def IncreasingDifferences (f : ℝ → ℝ) :=
  ∀ a b : ℝ, a ≤ b → Monotone (fun x => f (b+x) - f (a+x))

namespace IncreasingDifferences
variable {f g : ℝ → ℝ}
theorem plus (h : IncreasingDifferences f) (e : IncreasingDifferences g) :
    IncreasingDifferences (fun t => f t + g t) := by
  intro a b le x y z
  have m : f (b+x)-f (a+x) ≤ f (b+y)-f (a+y) := h a b le z
  have n : g (b+x)-g (a+x) ≤ g (b+y)-g (a+y) := e a b le z
  dsimp only; linarith
theorem times (h : IncreasingDifferences f) {v : ℝ} (p : 0 ≤ v) :
    IncreasingDifferences (fun t => v*f t) := by
  intro a b le x y z
  dsimp only
  rw [←mul_sub,←mul_sub];exact mul_le_mul_of_nonneg_left (h _ _ le z) p

theorem excess (u : ℝ) : IncreasingDifferences (fun x => max 0 (x-u)) := by
  intro a b le x y z
  dsimp only
  simp only [max_def];split_ifs <;> linarith

theorem shortage (u : ℝ) : IncreasingDifferences (fun x => max 0 (u-x)) := by
  intro a b le x y z
  have w : max 0 (b+x-u) - max 0 (a+x-u) ≤
      max 0 (b+y-u) - max 0 (a+y-u) := excess u a b le z
  have e (v : ℝ) : max 0 (u-v) = max 0 (v-u) - (v-u) := by
    simp only [max_def];split_ifs <;> linarith
  dsimp only
  rw [e,e,e,e];linarith
end IncreasingDifferences

namespace World
open Clock Finset
noncomputable section

variable {V I : Type} [DecidableEq V] (a : World V I)
def independent (t : ℝ) (f : ℝ → ℝ) (X Y : Finset V → ℝ) :=
  a.mean t (fun S => a.mean t (fun T => f (X S+Y T)))

theorem positive_joint {t : ℝ} (ht : 0 ≤ t) {f g : Finset V → ℝ}
    (x : Monotone f) (y : Monotone g) :
    a.mean t f * a.mean t g ≤ a.mean t (fun S => f S * g S) :=
  associated a.rates.nonneg ht x y

theorem positive_down {t : ℝ} (ht : 0 ≤ t) {f g : Finset V → ℝ}
    (x : Antitone f) (y : Antitone g) :
    a.mean t f * a.mean t g ≤ a.mean t (fun S => f S * g S) :=
  associated_down a.rates.nonneg ht x y

theorem supermodular {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (curved : IncreasingDifferences f)
    {X Y : Finset V → ℝ} (mx : Monotone X) (my : Monotone Y) :
    a.independent t f X Y ≤ a.mean t (fun S => f (X S + Y S)) := by
  suffices proof : ∀ B : Finset ℝ, ∀ Z : Finset V → ℝ, Monotone Z →
      (∀ S ⊆ a.U, Z S ∈ B) →
      a.independent t f Z Y ≤ a.mean t (fun S => f (Z S + Y S)) by
    exact proof (a.U.powerset.image X) X mx (fun S hs => mem_image_of_mem X (mem_powerset.mpr hs))
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro Z m vals
    have ne : B.Nonempty := ⟨_,vals _ (Subset.refl _)⟩
    let b := B.max' ne
    have bm : b ∈ B := max'_mem _ _
    rcases (B.erase b).eq_empty_or_nonempty with empty|more
    · have same (S) (hs : S ⊆ a.U) : Z S = b := by
        by_contra no
        have := mem_erase.mpr ⟨no,vals S hs⟩
        rw [empty] at this; contradiction
      apply le_of_eq
      unfold independent
      have l : a.mean t (fun S => a.mean t (fun T => f (Z S+Y T))) =
          a.mean t (fun _ => a.mean t (fun T => f (b+Y T))) :=
        a.cut fun S hs => by rw [same S hs]
      rw [l,a.const]
      exact a.cut fun S hs => by rw [same S hs]
    let r := (B.erase b).max' more
    have re : r ∈ B.erase b := max'_mem _ _
    have le : r ≤ b := le_max' _ _ (mem_erase.mp re).2
    let W := fun S => min r (Z S)
    have step (S) (hs : S ⊆ a.U) : Z S ≤ r ∨ Z S = b := by
      by_cases l : Z S = b
      · exact .inr l
      · exact .inl (le_max' _ _ (mem_erase.mpr ⟨l,vals S hs⟩))
    have ok (S) (hs : S ⊆ a.U) : W S ∈ B.erase b := by
      rcases step S hs with k|k
      · have rb := (mem_erase.mp re).1
        have s : Z S ≠ b := (k.trans_lt (lt_of_le_of_ne le rb)).ne
        rw [show W S = Z S from min_eq_right k]
        exact mem_erase.mpr ⟨s,vals S hs⟩
      · rw [show W S = r by dsimp [W];rw [k,min_eq_left le]];exact re
    have smaller := ih _ (erase_ssubset bm) W (fun _ _ l => min_le_min le_rfl (m l)) ok
    let flag (S) : ℝ := if b ≤ Z S then 1 else 0
    let lift (S) := f (b+Y S)-f (r+Y S)
    have part (S) (hs : S ⊆ a.U) (T) :
        f (Z S+Y T) = f (W S+Y T)+flag S*lift T := by
      rcases step S hs with k|k
      · have lt := k.trans_lt (lt_of_le_of_ne le (mem_erase.mp re).1)
        simp [W,flag,min_eq_right k,lt.not_ge]
      · simp [W,flag,lift,k,min_eq_left le]
    have fm : Monotone flag := by
      intro R S sub
      dsimp only [flag];split_ifs <;> first | exact zero_le_one | exact le_rfl | linarith [m sub]
    have lm : Monotone lift := fun _ _ sub => curved _ _ le (my sub)
    have left : a.independent t f Z Y =
        a.independent t f W Y + a.mean t flag*a.mean t lift := by
      unfold independent
      rw [← Lin.times,← Lin.add]
      apply a.cut
      intro S hs
      rw [← Lin.mul,← Lin.add]
      exact a.cut fun T _ => part _ hs T
    have right : a.mean t (fun S => f (Z S+Y S)) =
        a.mean t (fun S => f (W S+Y S)) + a.mean t (fun S => flag S*lift S) := by
      rw [← Lin.add]
      exact a.cut fun S hs => part S hs S
    rw [left,right]
    exact add_le_add smaller (a.positive_joint ht fm lm)
end
end World
end DD.Budget
