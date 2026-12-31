import Steiner.Instructions
import Steiner.Turing
import Steiner.ComponentTime
import Steiner.FacilityTime

/-!
# Uniform transfer to a finite program on four bit stacks

For one fixed source program the bank and its finite dispatch are
compiled away. No runtime argument tells the controller which branch to
take, how many rounds to execute, or which execution trajectory to use.
Only the raw external input bits are supplied to the resulting program.
-/

namespace KSum.BT.One.Control

theorem raw (ops : Operators) {Γ : World} {Δ : Scope}
    (u : Γ.I → Δ.I) (bound : Fits Γ (fun i => Δ.n (u i)))
    (initial : Works Γ (fun i => (Δ.input (u i)).tape)) {f : Δ.I → D}
    (h : Raw Δ f) : Works Γ (fun i => (f (u i)).tape) := by
  obtain ⟨p,hp,cp⟩ := h
  exact (source ops p initial (cp.lift u bound)).congr fun i => congrArg D.tape (hp (u i))

theorem fast (ops : Operators) {Γ : World} {Δ : Scope}
    (u : Γ.I → Δ.I) (bound : Fits Γ (fun i => Δ.n (u i)))
    (initial : Works Γ (fun i => (Δ.input (u i)).tape))
    {f : Δ.I → W} (h : Fast Δ f) : Works Γ (fun i => f (u i)) :=
  unframe_bits (raw ops u bound initial h.raw)

abbrev world {I : Type} (bits : I → W) (base : I → ℕ)
    (s : Poly base (fun i => (bits i).length)) : World :=
  ⟨I,base,bits,s⟩

theorem words (ops : Operators) {I : Type} {bits out : I → W} {base : I → ℕ}
    (s : Poly base (fun i => (bits i).length))
    (h : Fast (Words.inputScope bits base s) out) :
    Works (world bits base s) out :=
  fast ops (Δ := Words.inputScope bits base s) (Γ := world bits base s)
    id Poly.base (frame_bits (Works.input _)) h

theorem realize (ops : Operators) {I : Type} {bits out : I → W} {base : I → ℕ}
    (s : Poly base (fun i => (bits i).length))
    (h : Fast (Words.inputScope bits base s) out) :
    ∃ (p : Program) (d : ℕ), ∀ i, Runs p (bits i) (out i) ((base i+2)^d) :=
  (words ops s h).sound

end KSum.BT.One.Control

/-!
# Bit complexity on finite binary control

The input is exactly the graph word used in the functional theorems.
Each counted transition reads and writes at just one tape head.
The expression for the bound is only an upper limit on the trace.
-/
namespace KSum.Paper
open BT BT.One

def periods (a b : ℕ) := (b-1)/a + 1

def quotaTime (d a b L : ℕ) := 2 ^ (2 ^ ((64+d)*periods a b)) * (L+2)^d

theorem periods_le (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    (periods a b : ℝ) ≤ 2 / ((a:ℝ)/b) := by
  have hb : 0 < b := ha.trans_le hab
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have h : periods a b * a ≤ 2*b := by
    rw [periods,Nat.succ_mul]
    have := Nat.div_mul_le_self (b-1) a
    omega
  rw [div_div_eq_mul_div]
  exact (le_div_iff₀ ap).mpr (by exact_mod_cast h)

theorem horizon_cap (a b : ℕ) (ha : 0 < a) :
    horizon a b ≤ 8 * periods a b := by
  have hb : b ≤ periods a b * a := by
    rw [periods,Nat.succ_mul]
    have := Nat.mod_lt (b-1) ha
    have eq := Nat.mod_add_div (b-1) a
    rw [Nat.mul_comm a _] at eq
    omega
  change (8*b-1)/a+1 ≤ _
  apply (Nat.div_lt_iff_lt_mul ha).mpr
  rw [mul_assoc]
  have : 0 < periods a b * a := Nat.mul_pos (Nat.succ_pos _) ha
  omega

theorem time_le (d a b L : ℕ) (ha : 0 < a) :
    BT.time d (horizon a b) L ≤ quotaTime d a b L := by
  have h := horizon_cap a b ha
  have g : d ≤ d * periods a b := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold BT.time quotaTime
  rw [add_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Uniform even when the precision is part of the input. -/
theorem quotaRuns :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ g : Wire.Instance, Wire.wellFormed g →
      let t := Wire.input.put g
      Turing.Runs p t (Wire.machine t) (quotaTime d (Wire.epsNum g) (Wire.epsDen g) t.length) := by
  obtain ⟨p,d,run⟩ := (Control.words operators scale_input scale_fast).turing
  exact ⟨p,d,fun g hw => (run g).mono ((absorb d _ _).trans
    (time_le d _ _ _ hw.1))⟩

/-- The facility program may depend on the common height. The budget
and the numbers of vertices, clients, sites and edges remain inputs. -/
theorem siteRuns (h : ℕ) :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ g : Facility.Tape.Instance, Facility.Tape.wellFormed g →
      horizon (Facility.Tape.epsNum g) (Facility.Tape.epsDen g) = h →
      let t := Facility.Tape.input.put g
      Turing.Runs p t (Facility.Tape.machine t) ((t.length+2)^d) := by
  let bits := Facility.Tape.input.put
  let n := fun g => (bits g).length
  have s : Poly n (fun g => (bits g).length) := Poly.base
  have f := Words.fAtHeight (Γ := Words.inputScope bits n s) (g := fun i => i)
    (Words.input_fast bits n s) h
  obtain ⟨p,d,run⟩ := (Control.words operators (bits := bits) (out := Facility.Tape.wordAt h) s f).turing
  refine ⟨p,d,fun g hw hh => ?_⟩
  dsimp only
  rw [← Facility.Tape.wordAt_machine hw hh]
  exact run g

end KSum.Paper
