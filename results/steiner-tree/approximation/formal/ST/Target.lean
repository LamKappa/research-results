import KSum.Output
import Steiner.Turing

/-!
Independent targets for the fixed 277/200 claim.  Only the input codec,
the machine semantics and the physical graph are imported definitions.
No witness, solution or LP vector is supplied on the tape.
-/
namespace ST
open KSum

noncomputable def factor : ℝ :=
  (Real.log 4 - 1306 / 1000000) * (1 + 1 / 1000000) / (1 - 1 / 1000000)

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Network V E) (T : Finset V)

def Tree (F : Finset E) : Prop :=
  spans G F T ∧ Physical.Forest G F ∧
    (∀ e ∈ F, ∃ t ∈ T, Physical.Reach G F t (G.ends e).1) ∧
    (T.card ≤ 1 → F = ∅)

/-- The vertex set of a decoded output includes even isolated terminals. -/
def vertices (F : Finset E) : Finset V :=
  T ∪ F.image (fun e => (G.ends e).1) ∪ F.image (fun e => (G.ends e).2)

variable [Fintype E] (c : E → ℝ)

def rowFeasible (x : Finset V → ℝ) : Prop :=
  (∀ Q ∈ columns G T, 0 ≤ x Q) ∧
  ∀ π : V → V, ((parts T π - 1 : ℕ) : ℝ) ≤
    ∑ Q ∈ columns G T, x Q * ((parts Q π - 1 : ℕ) : ℝ)

def admissible : Set ℝ := { z | ∃ x, rowFeasible G T x ∧ objective G T c x = z }

noncomputable def valLP := sInf (admissible G T c)

def costs : Set ℝ := { z | ∃ F, spans G F T ∧ Physical.bill c F = z }

def Guaranteed (F : Finset E) : Prop :=
  Tree G T F ∧
  ∃ opt, IsLeast (costs G T c) opt ∧
    (opt = 0 → Physical.bill c F = 0) ∧
    (0 < opt → Physical.bill c F < (277/200:ℝ)*opt) ∧
    IsLeast (admissible G T c) (valLP G T c) ∧
    valLP G T c ≤ opt ∧ Physical.bill c F ≤ factor * valLP G T c

/-- Header 'false' means infeasible. On success the entire remaining
tape is a duplicate-free list of valid original edge numbers. -/
def Returned {m : ℕ} (d : E ≃ Fin m) (out : List Bool) : Prop :=
  (out = [false] ∧ ¬ ∃ F, spans G F T) ∨
  ∃ l : List E, l.Nodup ∧
    out = true :: Wire.natCodec.list.put (l.map fun e => (d e).val) ∧
    Guaranteed G T c l.toFinset

/-- Fixed harmless fields in the existing input codec are all one.
No running-time bound, advice, representation proof, or solution is an input. -/
def Main : Prop :=
  ∃ (p : KSum.BT.One.Turing.Machine) (d : ℕ),
   ∀ {X I : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
      (g : Network X I) (ts : List X) (w : I → ℚ) (_ : ∀ i, 0 ≤ w i)
      {n m : ℕ} (u : X ≃ Fin n) (e : I ≃ Fin m),
      let t := Wire.input.put (Representation.encode g ts w 1 1 1 u e)
      ∃ out, KSum.BT.One.Turing.Runs p t out ((t.length+2)^d) ∧
        Returned g ts.toFinset (fun i => (w i : ℝ)) e out

end ST
