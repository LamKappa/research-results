import BOne.CellWeak
import BOne.CellPenalty

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! A common supremum over finite dimensional frames. A sample
includes all instance arguments. A change of cell or positions leaves
the model and the unit stationary data fixed. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c : ℝ}

structure Sample (K : Type) [Field K] where
  X : Type
  E : Type
  [metric : MetricSpace X]
  [complete : CompleteSpace X]
  [group : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]
  M : Model K X
  H : Frame M.T E
  N : Finset E
  e : E
  he : ‖e‖=1
  x : X
  y : X
  z : X
  i : E
  j : E
  k : E
  r : ℝ
  s : ℝ
  t : ℝ
  d : Rig M H x y z r s t

attribute [instance] Sample.metric Sample.complete Sample.group Sample.inner Sample.finite
  Sample.meas Sample.borel

def Sample.size (p : Sample K) := mass p.N p.e
def Sample.raw (p : Sample K) := deficit p.M p.H p.N p.e p.x p.y p.z p.i p.j p.k p.r p.s p.t
def Sample.value (p : Sample K) (ε : ℝ) :=
  net p.M p.H p.N p.e p.x p.y p.z p.i p.j p.k p.r p.s p.t ε
def Sample.amount (p : Sample K) (ε : ℝ) := p.value ε / p.size
def Sample.part (p : Sample K) (N : Finset p.E) : Sample K := {p with N}
def Sample.locate (p : Sample K) (i j k : p.E) : Sample K := {p with i,j,k}
def Sample.cycle (p : Sample K) : Sample K :=
  {p with x:=p.y,y:=p.z,z:=p.x,i:=p.j,j:=p.k,k:=p.i,r:=p.s,s:=p.t,t:=p.r,d:=p.d.cycle}
def Sample.good (p : Sample K) := 0 < p.size

def values (K : Type) [Field K] (ε : ℝ) :=
  {q : ℝ | ∃ p : Sample K, p.good ∧ p.amount ε=q}
def peak (K : Type) [Field K] (ε : ℝ) := sSup (values K ε)

variable (p : Sample K) {ε : ℝ}
theorem Sample.nonneg : 0 ≤ p.size := by rw [size,mass_eval];exact measureReal_nonneg
theorem Sample.bounded (fl : Flat K) (hε : 0 ≤ ε) : p.value ε ≤ p.size :=
  net_bound _ _ _ _ _ _ _ _ _ hε fl p.d

theorem Sample.cycle_value (ε : ℝ) : p.cycle.value ε=p.value ε :=
  net_cycle _ _ _ _ _ _ _ _ _

theorem Sample.cycle_amount (ε : ℝ) : p.cycle.amount ε=p.amount ε := by
  rw [amount,amount,cycle_value]
  rfl

theorem values_bdd (fl : Flat K) (hε : 0 ≤ ε) : BddAbove (values K ε) := by
  refine ⟨1,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact (div_le_one hq).mpr (q.bounded fl hε)

theorem Sample.le_peak (fl : Flat K) (hε : 0 ≤ ε) (h : p.good) : p.amount ε ≤ peak K ε :=
  le_csSup (values_bdd fl hε) ⟨p,h,rfl⟩

theorem Sample.at_most (fl : Flat K) (hε : 0 ≤ ε) :
    p.value ε ≤ peak K ε * p.size := by
  rcases p.nonneg.eq_or_lt with he|he
  · exact (p.bounded fl hε).trans_eq (by rw [←he,mul_zero])
  exact (div_le_iff₀ he).mp (p.le_peak fl hε he)

theorem upper [CompleteSpace X] (fl : Flat K) (hε : 0 ≤ ε)
    (N : Finset E) (e : E) (he : ‖e‖=1) (i j k : E) (d : Rig M H x y z r s t) :
    net M H N e x y z i j k r s t ε ≤ peak K ε * mass N e :=
  Sample.at_most (K:=K)
    { X:=X,E:=E,M:=M,H:=H,N:=N,e:=e,he:=he,x:=x,y:=y,z:=z,i:=i,j:=j,k:=k,
      r:=r,s:=s,t:=t,d:=d } fl hε

theorem near_peak (u : (values K ε).Nonempty) {v : ℝ} (h : v < peak K ε) :
    ∃ p : Sample K, v * p.size < p.value ε := by
  obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := exists_lt_of_lt_csSup u h
  exact ⟨p,(lt_div_iff₀ hp).mp h⟩

end BOne.Cell
