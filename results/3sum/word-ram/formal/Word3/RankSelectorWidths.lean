import Word3.RankSelectorArea

/-! Word magnitude for the temporary histogram table, products, frame
accumulators, return potential and the initial field construction. -/
set_option autoImplicit false
namespace Word3.Rank.Deploy.Job
open Word3.Ram CellRam
variable {X : Type} {p k K v s w B : ℕ} [hp : Fact p.Prime] {J : Job p k}

def firstPeak (J : Job p k) :=
  p + J.power + BinData.width p k + (J.n^2+J.n^2) + (J.n+1)^k +
    J.dim^k + BinData.cap p k J.dim J.n

def lastPeak (J : Job p k) :=
  p^J.h + J.coordinates + stride p k + (J.n^2+1) +
    (J.n^2+1)^k + J.coordinates * J.cellBudget

def peak (J : Job p k) (B : ℕ) :=
  (J.n+2)^Raw.wordFactor p J.b J.κ (2*k) + J.firstPeak +
    GateRam.limit p J.n J.dim k B + J.lastPeak

theorem scheduled (room : J.Area K v s) (sw : s ≤ w) (hw : J.peak B ≤ w) :
    J.Widths s w B := by
  unfold peak firstPeak at hw
  exact ⟨⟨⟨room.base,sw,by omega,by omega,by omega⟩,
    room.table,by omega,by omega,by omega,by omega,by omega⟩,by omega⟩

theorem capacity (valid : J.Valid) (room : J.Area K v s) (sw : s ≤ w) (hw : J.peak B ≤ w) :
    J.Capacity s w K (K + J.x.c*p^J.h + v) := by
  have reg := (scheduled room sw hw).toFits.regions valid
  unfold peak lastPeak cellBudget at hw
  exact ⟨reg,room.placed,Nat.le_add_right _ _,by omega,by omega,by omega,by omega,by omega,by omega⟩

namespace Rates
variable {F : X → Job p k} {M U : X → ℕ} (R : Rates F M)
include R

theorem first_peak (hm : Bound (count F) M) :
    Bound (count F) (fun x => (F x).firstPeak) := by
  let N := count F
  have n : Bound N N := ⟨1,fun _ => by simp⟩
  have d := R.dim.bound
  obtain ⟨u,hu⟩ := d
  have b : Bound N (fun x => BinData.cap p k (F x).dim (F x).n) :=
    ⟨BinData.capExp p k u,fun x => BinData.cap_short p k (hu x)⟩
  have base := ((Bound.const N p).add (hm.of_le R.label)).add (Bound.const N (BinData.width p k))
  exact (((base.add ((n.pow 2).add (n.pow 2))).add ((n.add (Bound.const N 1)).pow k)).add
    (R.dim.bound.pow k)).add b

theorem last_peak (hm : Bound (count F) M) :
    Bound (count F) (fun x => (F x).lastPeak) := by
  let N := count F
  have n : Bound N N := ⟨1,fun _ => by simp⟩
  have h : Bound N (fun x => p^(F x).h) := by
    apply hm.of_le
    intro x
    exact (Nat.pow_le_pow_right hp.out.pos (by omega :
      (F x).h ≤ (F x).h+(F x).l+(F x).t)).trans (R.label x)
  have c := R.dim.bound.pow (k+k)
  have pair := (n.pow 2).add (Bound.const N 1)
  have cell : Bound N (fun x => (F x).cellBudget) :=
    (hm.of_le R.cells).mul ((Bound.const N ((CellRam.pairs p k)^k)).mul (pair.pow k))
  exact ((((h.add c).add (Bound.const N (stride p k))).add pair).add (pair.pow k)).add (c.mul cell)

theorem peak_bound (hm : Bound (count F) M) (hu : Bound (count F) U)
    (degree : ℕ) (eq : ∀ x, Raw.wordFactor p (F x).b (F x).κ (2*k) = degree) :
    Bound (count F) (fun x => (F x).peak (U x)) := by
  obtain ⟨u,d⟩ := R.dim.bound
  obtain ⟨v,b⟩ := hu
  have gates : Bound (count F) (fun x => GateRam.limit p (F x).n (F x).dim k (U x)) :=
    ⟨GateRam.exponent p k u v,fun x => GateRam.short p k (d x) (b x)⟩
  have raw : Bound (count F) (fun x => ((F x).n+2)^Raw.wordFactor p (F x).b (F x).κ (2*k)) :=
    ⟨degree,fun x => by dsimp only [count];rw [eq]⟩
  exact ((raw.add (R.first_peak hm)).add gates).add (R.last_peak hm)

end Rates
end Word3.Rank.Deploy.Job
