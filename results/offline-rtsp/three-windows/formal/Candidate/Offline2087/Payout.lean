import Candidate.Offline2087.Redemption
import Candidate.Offline2087.QuotaWalk

/-! Give a separate ticket to each priced arc. A call to D1 uses the
sum of the ticket values for each vertex. The root can be credited once
immediately, including when it is itself the target of several tickets. -/
namespace Offline2087.Window
open OnlineRTSP OnlineRTSP.Network Quota Payment Price

variable {V : Type} [DecidableEq V] {vs : List V}
    {o : V} {d : Space V} {D : Rat} {F : Fund V} {p y : V → Rat}

def exclude (o : V) (p : V → Rat) (v : V) := if v=o then 0 else p v
def actual (vs : List V) (o : V) (d : Space V) (D : Rat) (p y : V → Rat)
    (F : Fund V) : Request V := ⟨vs,o,d,exclude o p,y,F,D⟩

theorem exclude_ok (full : ∀ v, v ∈ vs) (nd : vs.Nodup) (dia : Diameter d D)
    (n : ∀ v ∈ vs, 0 ≤ p v) (h : RootCuts vs o F y) :
    (actual vs o d D p y F).Valid := by
  refine ⟨full,nd,dia,fun v m => ?_,ite_eq_left rfl,h⟩
  change 0 ≤ exclude o p v
  unfold exclude;split
  · exact Rat.le_refl
  · exact n v m

theorem exclude_transfer (n : ∀ v ∈ vs, 0 ≤ p v) (h : RootCuts vs o F y)
    (w : List V) (hit : quota vs (exclude o p) y ≤ gain vs (exclude o p) (o::w)) :
    quota vs p y ≤ gain vs p (o::w) := by
  have k : quota vs p y+gain vs (exclude o p) (o::w) ≤
      gain vs p (o::w)+quota vs (exclude o p) y := by
    unfold quota gain
    rw [←sumOn_add,←sumOn_add]
    apply sumOn_mono;intro v m
    by_cases e : v=o
    · subst v
      have b := Rat.mul_le_mul_of_nonneg_left (h.cov o m).2 (n _ m)
      simp only [exclude,ite_true,List.mem_cons_self];grind
    · simp only [exclude,ite_eq_right e];grind
  grind

def adjust (Y : V → Vector3) (j : Nat) (h : Ticket V → Bool) (l : List (Ticket V)) (v : V) :=
  sumOn l (fun t => if t.site=v then credit Y j h t else 0)

theorem folded (vs : List V) (full : ∀ v, v ∈ vs) (nd : vs.Nodup)
    (l : List (Ticket V)) (f : Ticket V → Rat) (g : V → Rat) :
    sumOn vs (fun v => (sumOn l (fun t => if t.site=v then f t else 0))*g v) =
    sumOn l (fun t => g t.site*f t) := by
  simp only [←sum_scale]
  rw [commute vs l (fun v t => (if t.site=v then f t else 0)*g v)]
  apply sumOn_congr;intro t _
  rw [←sum_one nd (full t.site) (fun v => g v*f t)]
  apply sumOn_congr;intro v _
  split <;> grind

variable {Y : V → Column} {l : List (Ticket V)} {j : Nat} {h : Ticket V → Bool}

theorem adjusted_nn (n : ∀ t ∈ l, 0 ≤ t.value) (v : V) :
    0 ≤ adjust (fun u => values (Y u)) j h l v := by
  apply nn_sum;intro t m
  split
  · unfold credit
    split
    · exact Rat.mul_nonneg (n t m) (residual_unit (Y t.site) _).1
    · exact Rat.le_refl
  · exact Rat.le_refl

theorem paid_eq (full : ∀ v, v ∈ vs) (nd : vs.Nodup)
    (Y : V → Vector3) (j : Nat) (h : Ticket V → Bool) (l : List (Ticket V)) (w : List V) :
    gain vs (adjust Y j h l) w = sumOn l (Window.paid Y j h w) := by
  have a := folded vs full nd l (credit Y j h) (fun v => if v ∈ w then 1 else 0)
  unfold gain adjust
  calc
    _ = sumOn vs (fun v => (sumOn l (fun t => if t.site=v then credit Y j h t else 0)) *
        (if v ∈ w then 1 else 0)) := sumOn_congr _ (fun v _ => by split <;> grind)
    _ = _ := a
    _ = _ := sumOn_congr _ (fun t _ => by unfold Window.paid;split <;> grind)

def quotaInput (vs : List V) (o : V) (d : Space V) (D : Rat) (F : Fund V)
    (Y : V → Column) (j : Nat) (h : Ticket V → Bool) (l : List (Ticket V)) :=
  actual vs o d D (adjust (fun u => values (Y u)) j h l)
    (fun v => hitRate (values (Y v)) j) F

theorem receive (full : ∀ v, v ∈ vs) (nd : vs.Nodup) (dia : Diameter d D)
    (cut : RootCuts vs o F (fun v => hitRate (values (Y v)) j))
    (n : ∀ t ∈ l, 0 ≤ t.value) (h : Ticket V → Bool) :
    let r := quotaInput vs o d D F Y j h l
    r.Valid ∧ via d o o r.order ≤ 2*price d F+14*D ∧
      meets (fun v => values (Y v)) l j h (o::r.order) := by
  let Z := fun v => values (Y v)
  let r := quotaInput vs o d D F Y j h l
  have z : ∀ v ∈ vs, 0 ≤ adjust Z j h l v := fun v _ => adjusted_nn n v
  have ok : r.Valid := exclude_ok full nd dia z cut
  obtain ⟨hit,bill⟩ := ok.succeeds
  have w := exclude_transfer z cut r.order hit
  rw [paid_eq full nd,quota] at w
  unfold adjust at w
  rw [folded vs full nd] at w
  exact ⟨ok,bill,w⟩

end Offline2087.Window
