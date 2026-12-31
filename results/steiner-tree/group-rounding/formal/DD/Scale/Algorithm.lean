import DD.Scale.Assemble
import DD.Scale.Prune
import DD.Scale.Pick

/-! Multiple offsets are tried without knowing the comparison. The
same winning support is pruned by actual connectivity tests. -/
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]

def combine (buy : Engine V (Edge V E)) (G : Network V E) (w : E → ℚ)
    (vs : List V) (es : List E) (T : List V) (N W : ℕ) :=
  winner w (variant buy G w vs es T N W) W

def solve (buy : Engine V (Edge V E)) (G : Network V E) (w : E → ℚ)
    (vs : List V) (es : List E) (T : List V) (N W : ℕ) : Option (Finset E) :=
  if T.isEmpty then some ∅
  else if spansTest G es T es.toFinset then some (polish G es T (combine buy G w vs es T N W))
  else none

variable {G : Network V E} {w : E → ℚ} {es : List E} {vs T : List V}
    {N W : ℕ} {buy : Engine V (Edge V E)} {F : Finset E} {α : ℝ}

theorem combine_ok (p : Good buy (2^W) α) (a : 0 ≤ α)
    (v : ∀ i, i ∈ vs) (e : ∀ i, i ∈ es) (m : Fits w es N) (u : 0 < W)
    (ne : T.toFinset.Nonempty) (comp : spans G F T.toFinset) :
    let P := combine buy G w vs es T N W
    spans G P T.toFinset ∧
      bill (fee w) P ≤ α*(1+4/(W:ℝ))*bill (fee w) F := by
  intro P
  let A := variant buy G w vs es T N W
  obtain ⟨d,h,b⟩ := select w A u
  have g (x : ℕ) (r : x < W) := one_offset p a v e m _ comp ne r
  refine ⟨?_,average w A W u a _ (fun i hi => (g i hi).2)
    (total_exposure m.price_nonneg comp ne N W _)⟩
  change spans G (winner w A W) _
  rw [b];exact (g d h).1

def Certified (G : Network V E) (w : E → ℚ) (T : Finset V)
    (P : Option (Finset E)) (d : ℝ) :=
  (P = none ↔ ¬∃ F, spans G F T) ∧ ∀ A, P = some A → Tree G T A ∧
    ∀ F, spans G F T → bill (fee w) A ≤ d*bill (fee w) F

theorem solve_ok (p : Good buy (2^W) α) (a : 0 ≤ α) (G : Network V E)
    (v : ∀ i, i ∈ vs) (e : ∀ i, i ∈ es) (m : Fits w es N) (u : 0 < W) (T : List V) :
    Certified G w T.toFinset (solve buy G w vs es T N W) (α*(1+4/(W:ℝ))) := by
  have nonneg := nn m.price_nonneg
  rw [solve]
  split
  · rename_i t
    have k : T.toFinset.card ≤ 1 := by
      have h := List.isEmpty_iff.mp t
      simp [h]
    have z : Tree G T.toFinset ∅ := small_tree k
    refine ⟨iff_of_false (by simp) (not_not.mpr ⟨_,z.1⟩),?_⟩
    intro P h
    cases h
    refine ⟨z,fun F _ => ?_⟩
    rw [bill,sum_empty]
    exact mul_nonneg (mul_nonneg a (by positivity)) (price_nn nonneg _)
  · rename_i ne
    have t : T.toFinset.Nonempty := by
      cases T with
      | nil => exact (ne rfl).elim
      | cons v l => exact ⟨v,by simp⟩
    split
    · rename_i yes
      have witness := (possible e).mp yes
      refine ⟨iff_of_false (by simp) (not_not.mpr witness),?_⟩
      intro B eq
      cases eq
      obtain ⟨D,good⟩ := witness
      obtain ⟨sub,result⟩ := polished e (T:=T) (combine_ok p a v e m u t good).1
      exact ⟨result,fun F f => (price_mono nonneg sub).trans (combine_ok p a v e m u t f).2⟩
    · rename_i no
      exact ⟨iff_of_true rfl (mt (possible e).mpr no),by simp⟩
end
end DD.Scale
