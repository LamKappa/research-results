import Candidate.RealBalance
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}

variable {vs : List V} {pending : V → Bool} {B q : Rat}

variable {left : V → List V} {done : List V} {id0 : Nat}

def totals {I : Type} (u : GroupData I) := sumOn u.clients u.residual

theorem total_residual (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (unit : totalPrice d pool se t=1) (sub : X ⊆ backbone d pool se t o) (nd : X.Nodup)
    (short : Shortened d pool se t X left) :
    totals (balanceBook d pool se t o X left)=sumOn X (residueAt d se t X left) := by
  let u := balanceBook d pool se t o X left
  have b : Bounds u := balance_sound h all unit sub short
  have eq : u.residual=residueAt d se t X left := by
    exact fixed_remaining d pool se t o X (fun _ => 0) 0 left (fun _ _ => 0)
  have full : sumOn (backbone d pool se t o) u.residual=sumOn X u.residual :=
    compact_sum nd (h.nd.filter _) sub (fun x m => by rw [eq];simp [residueAt,m])
  have a := live_sum (l:=backbone d pool se t o) (f:=u.mu) (g:=u.residual) (by
    intro x _ off;have := b.residual_nonneg x;have := b.shortened x;grind)
  change sumOn u.clients u.residual=_
  exact a.trans (full.trans (congrArg (sumOn X) eq))

end OnlineRTSP.Geo

namespace OnlineRTSP.Deterministic
open Geo Network
variable {I : Type} {u : GroupData I} {x s t : Rat} {c : Cell}

def fromReturn (u : GroupData I) (c : Cell) (x s t : Rat) : Launch :=
  ⟨c,x,if c.wing.openY then x-s else 0,s,t-(1-basis c.target),totals u,
    vectorize u u.mu,vectorize u u.residual⟩

theorem from_tick (u : GroupData I) (c : Cell) (x s t : Rat) :
    t=trigger (fromReturn u c x s t) := by
  change t=1-basis c.target+(t-(1-basis c.target));grind

theorem work_charge (b : Bounds u) (i : Index) :
    0 ≤ 3/2*vectorize u u.mu i-vectorize u u.residual i := by
  have cap : Batch.mass u.residual (bag u i) ≤ 3/2*Batch.mass u.mu (bag u i) := by
    unfold Batch.mass;rw [←sum_left_scale]
    exact sumOn_mono _ (fun x _ => b.shortened x)
  change 0 ≤ 3/2*Batch.mass u.mu (bag u i)-Batch.mass u.residual (bag u i)
  grind

theorem from_legal (b : Bounds u) (short : 0 ≤ s) (keep : s ≤ x)
    (minT : 1-basis c.target ≤ t)
    (paid : t-(1-basis c.target)+totals u ≤ 3/2) :
    let A := fromReturn u c x s t
    A.Legal ∧ A.length ≤ A.x-A.y := by
  have nonneg : 0 ≤ totals u := nn_sum (fun _ _ => b.residual_nonneg _)
  have credit := (group_total u b u.mu).trans b.normalized
  have left : total (vectorize u u.residual)=totals u := group_total u b _
  have dec : ∀ i, 0 ≤ (fromReturn u c x s t).dec i := work_charge b
  have cap : 0 ≤ (if c.wing.openY then x-s else 0) ∧
      (if c.wing.openY then x-s else 0) ≤ x ∧
      s ≤ x-(if c.wing.openY then x-s else 0) := by split <;> grind
  exact ⟨⟨Rat.le_trans short keep,cap.1,cap.2.1,by intro m;change c.wing.openY=false at m;simp [fromReturn,m],
    by dsimp only [fromReturn];grind,by dsimp only [Launch.L,fromReturn];grind,nonneg,left,credit,dec⟩,cap.2.2⟩

end OnlineRTSP.Deterministic
