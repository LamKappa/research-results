import Word3.BatchMatch

/-! Count all group invocations, the record tape, the complete scan of
the per-group requests and the usable compact workspace together. -/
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

theorem query_budget :
    x.batches * x.reads ≤ x.z ^ 29368005 := by
  have h := Budget.output_bound (e:=x.e) x.grid T.ready.batches
    (x.target_size.trans x.fit.enough)
  unfold batches reads Budget.groups Budget.copies
  rw [←x.request_count] at h
  exact (by ac_rfl : p^x.d*(2^x.d*T.block.batches^x.l)*
    Budget.cosets p m x.l x.e*(x.data.target.card*x.rest) =
    2^x.d * T.block.batches^x.l * Budget.cosets p m x.l x.e *
      (x.data.target.card*(p^x.d*x.rest))).trans_le h

theorem keys_budget : x.batches * (x.count+1) ≤ 3*x.z^29369633 := by
  have hg := Budget.group_bound (e:=x.e) x.grid T.ready.batches
  have b : x.count+1 ≤ 3*x.z^Scale.reserve := by
    have h : x.n ≤ x.z^Scale.reserve := x.fit.enough
    have hn : 1 < x.n := (le_max_left _ _ : 2 ≤ Scale.cutoff κ m k).trans x.large
    unfold count;have := x.lengthA;have := x.lengthB;omega
  have q := relax x.grid.pos (times hg (le_refl (x.z^Scale.reserve)))
    (by decide : 5526404+Scale.reserve ≤ 29369633)
  apply (Nat.mul_le_mul_left x.batches b).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ q

variable (U : Panel.Engine T)
def groupCost := 2*x.count+x.ticks U+x.reads
def bill := x.batches*(x.groupCost U+1)
def rate := 96*U.factor+10112+7

theorem cost_bound : x.bill U ≤ rate U * x.z ^ 29369633 := by
  have hv := x.keys_budget
  have ht : x.batches*x.ticks U ≤ (96*U.factor+10112)*x.z ^ 29369633 := by
    unfold z;exact x.costs U
  have hr := relax x.grid.pos x.query_budget (by decide : 29368005 ≤ 29369633)
  rw [bill,groupCost,rate,add_mul]
  have e : ∀ a b c d : ℕ, a*(2*b+c+d+1) ≤ 2*(a*(b+1))+a*c+a*d := by
    intro a b c d
    simp only [Nat.mul_add,Nat.mul_one,mul_left_comm a 2];omega
  exact (e _ _ _ _).trans (by omega)

theorem cell_bound : x.cells ≤ x.z ^ 26604802 :=
  Budget.space_bound x.grid (x.lengthC.trans x.fit.enough)

theorem span : x.cells+x.space U ≤ x.z^26604804 := by
  have step : 119 ≤ x.z := Nat.le_trans (by decide) x.grid.zbig
  have hv : x.space U ≤ 119*x.z^26473611 := by
    unfold z;exact x.area U
  have up := relax x.grid.pos (hv.trans (times (one step) le_rfl))
    (by decide : 1+26473611 ≤ 26604802)
  exact relax x.grid.pos (increase x.grid.large x.cell_bound up)
    (by decide : 26604802+1 ≤ 26604804)

end Task
end Word3.DenseJob
