import Word3.BatchRecords
/-! Exact group readback at a live local base. The workspace does not
have to be clear. Each input is one two-word record per distinct key. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
namespace Task
variable (x : Task T w)
variable (U : Panel.Engine T) (u : x.Chunk)

def cap := U.capacity x.v x.e
def space := x.cap U+2*x.count
def ticks := U.ticks x.v x.e x.count
def keys := U.addresses (x.column u) (x.records u).rows

def answer := Panel.signalAt T x.data x.fa x.fb (x.delta u) u.1.1 u.1.2.1 x.level u.2 (x.column u)

def Slab (B : ℕ) (y : Store) : Prop :=
  ∀ h a q s, y (B+address U.alpha h a q s) = x.answer u h a q s

theorem card : Fintype.card (Binary x.j) ≤ (x.n+2)^2 := by
  rw [binary_card]
  exact (Nat.pow_le_pow_right (by decide) x.level).trans
    (x.grid.ell_pow.trans (Scale.fits_square x.fit (by decide)))

theorem run {D : Device} {B : ℕ} {s : Store}
    (hs : U.Prepared x.v x.e B s (x.column u) (x.records u))
    (space : Relocate.Area D B (x.space U))
    (wide : (x.n+2)^U.degree w ≤ D.limit) (fit : Fits D.limit s) :
    Achieves D U.code s (x.ticks U) fun y => y 0 = B ∧ Fits D.limit y ∧ x.Slab U u B y ∧
      ∀ i ≥ 9, i < B ∨ B+x.cap U ≤ i → y i = s i := by
  have mass : x.count ≤ (x.n+2)^2 := by
    have h := Nat.mul_le_mul_right (x.n+2) (show 2 ≤ x.n+2 by omega)
    rw [pow_two];have := x.lengthA;have := x.lengthB;unfold count;omega
  have e (z : Fin (x.data.left.card+x.data.right.card)) :
      x.keys U u z.val = recordAddr U.alpha (x.column u) ((x.records u).rows z) := by
    unfold keys Panel.Engine.addresses
    rw [dite_eq_left z.isLt]
  obtain ⟨_,_,hr⟩ := records_run (dev:=D) T.toStock U.alpha U.core U.checks (x.column u)
    (x.records u).rows (x.keys U u) (x.records u).weight e x.fit x.tail
    x.card mass (x.records_bound u)
    hs.depth hs.tail hs.size hs.count hs.items space wide hs.base fit
  apply hr.imp
  rintro y ⟨h₀,hf,hout,_,hk⟩
  refine ⟨h₀,hf,?_,hk⟩
  have h₁ := x.left_eq u
  have h₂ := x.right_eq u
  dsimp only at h₁ h₂
  rw [h₁,h₂] at hout
  exact hout

theorem area : x.space U ≤ 119*(Scale.root m k x.v)^26473611 :=
  U.size (v:=x.v) x.tail x.fit.enough (by unfold count; have := x.lengthA;have := x.lengthB;omega)

theorem costs : x.batches * x.ticks U ≤ (96*U.factor+10112) * (Scale.root m k x.v) ^ 29369633 :=
  U.per_round (v:=x.v) x.grid x.tail x.fit.enough (by unfold count; have := x.lengthA;have := x.lengthB;omega)

end Task
end Word3.DenseJob
