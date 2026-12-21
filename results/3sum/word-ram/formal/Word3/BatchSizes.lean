import Word3.BatchLocation
import Word3.SignalBound

/-! Sizes governing signed readout magnitudes. -/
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

theorem budget {i a : ℕ} (h : a ≤ x.z^i) (e : i ≤ Scale.reserve-1) : a ≤ x.n+2 :=
  h.trans ((Nat.pow_le_pow_right x.grid.pos e).trans (x.fit.large.trans (Nat.le_add_right ..)))

theorem high_small : p^x.h ≤ x.n+2 := x.budget x.grid.dimensions.2.1 (by decide)

theorem full_small : Fintype.card x.U ≤ x.n+2 := by
  have a : x.rest ≤ p^x.h := by
    rw [←x.request_count]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (NeZero.pos _))
  have e : Fintype.card x.U = x.rest := by
    change Fintype.card (Fin x.l → Dims.Full p (25*m)) = _
    rw [Fintype.card_fun,Fintype.card_fin]
  exact e.le.trans (a.trans x.high_small)

theorem leaf_small : Fintype.card (Fin x.l → Dims.Leaf p (25*m)) ≤ x.n+2 := by
  let f : (Fin x.l → Dims.Leaf p (25*m)) → x.U := fun y i => (0,y i)
  have inj : Function.Injective f :=
    fun _ _ h => funext fun i => congrArg Prod.snd (congrFun h i)
  exact (Fintype.card_le_of_injective f inj).trans x.full_small

theorem band_small : Fintype.card (BandAll p (25*m) x.l) ≤ x.n+2 := by
  have h := (Fintype.card_congr (bandMap p m x.l).toEquiv).symm
  have g : Fintype.card (Direct p (lowRows p m x.l)) = p^lowRows p m x.l := by
    unfold Direct
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact h.le.trans (g.le.trans (x.budget x.grid.dimensions.2.2.2.1 (by decide)))

theorem tail_small : Fintype.card (Tail p x.e) ≤ x.n+2 := by
  unfold Tail
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact (Nat.pow_le_pow_right (NeZero.pos _) x.tail).trans
    (x.budget x.grid.dimensions.2.2.2.2.2 (by decide))

theorem part_small : Fintype.card (Binary x.j) ≤ x.n+2 := by
  rw [binary_card]
  exact (Nat.pow_le_pow_right (by decide) x.level).trans (x.budget x.grid.ell_pow (by decide))

end Task
end Word3.DenseJob
