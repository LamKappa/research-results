import Word3.RankSelectorRates

/-! Prices of a menu inspection include all proposed ordinals, even
when the selected row occurs early. The bound uses the same code as
the correctness and storage statements. -/
set_option autoImplicit false
namespace Word3.Rank.Deploy.Job.Rates
open Word3.Ram
variable {X : Type} {p k : ℕ} [hp : Fact p.Prime]
variable {J : X → Job p k} {v e i t q a : X → ℕ} (R : Rates J v)
include R

theorem start : Clock (count J) v (fun x => bootTime (J x)) :=
  ((((R.raw.left 32).extra 34).extra 960).add (R.length.left 1250)).extra 640

theorem first_gate : Clock (count J) v (fun x => (first p (J x).n).price 0) :=
  ((R.length.left 2).left (54*p+451)).extra 618

theorem second_gate : Clock (count J) v (fun x => (J x).priceB) :=
  ((R.length.extra 1).mul (R.dim.pow k)).left (BinData.timeCoeff p k)

theorem commit : Clock (count J) v (fun x => installTicks p (J x).n) := by
  have n := R.length
  have a : Clock (count J) v (fun x => Partition.price p (J x).n) :=
    (((n.num p).left 54).add (n.left 329)).extra 126
  have b : Clock (count J) v (fun x => Partition.sideTicks p (J x).n) :=
    (a.add (n.left 122)).extra 174
  have c : Clock (count J) v (fun x => commitTicks p (J x).n) :=
    (b.add (n.num 139)).extra 193
  exact (((c.left 3).extra 2).add ((n.left 3).num 139)).extra 178

theorem cycle_cost (slots : Tiny (count J) a) (third : Clock (count J) v e)
    (second : Clock (count J) v q) :
    Clock (count J) v (fun x => cycleTime (a x) ((J x).rowTime (q x) ((J x).priceC (e x)))) := by
  have menu := entries_tiny J _ R.dim
  have test := ((((R.first_gate.extra 406).add second).add (R.weighted third)).by_left menu).extra 107
  exact ((((test.add R.commit).extra 1).extra 21).by_left slots).extra 20

theorem mark : Clock (count J) v (fun x => (J x).markingPrice) := by
  have power : Clock (count J) v (fun x => (J x).power) :=
    Clock.below _ (fun x => (R.label x).trans (Nat.le_succ _))
  have side : Clock (count J) v (fun x => (J x).sidePrice) :=
    ((power.num 54).add (R.length.left 626)).extra 204
  exact ((R.all.num 54).add (side.left 2)).extra 75

theorem total (emit : Clock (count J) v e) (init : Clock (count J) v i)
    (probe : Clock (count J) v t) :
    Clock (count J) v (fun x => (J x).fullPrice (e x) (i x) (t x)) := by
  have head := ((R.first_gate.add R.second_gate).add (R.weighted emit)).extra 70
  have high := R.cycle_cost R.high emit R.second_gate
  have middle := R.cycle_cost R.middle emit R.second_gate
  have last := R.cycle_cost R.tail emit probe
  have driver := ((((head.add high).add middle).add init).add last).extra 72
  exact (((R.start.add driver).extra 1).add R.mark).extra 1

end Word3.Rank.Deploy.Job.Rates
