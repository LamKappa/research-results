import Candidate.Offline2087.Fund
import Candidate.Offline2087.TwoTrees

/-! Appendix D.2. A loaded family of root and ordinary blocks.
Every inequality is about this same dual history; no separation or LP
duality axiom is needed. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment Price
abbrev Side (V : Type) := V → Bool
structure Lot (V : Type) where
  side : Side V
  amount : Rat

variable {V : Type}
def inside (vs : List V) (C S : Side V) := vs.all fun v => !C v || S v
def region (vs : List V) (p : V → Rat) (S : Side V) := sumOn vs (fun v => if S v then p v else 0)
def debt (vs : List V) (z : List (Lot V)) (S : Side V) :=
  sumOn z (fun t => if inside vs t.side S then t.amount else 0)
def useOn (e : Edge V) (t : Lot V) := if crosses t.side e then t.amount else 0
def load (z : List (Lot V)) (e : Edge V) := sumOn z (useOn e)
def amount (z : List (Lot V)) := sumOn z Lot.amount
def awayAmount (o : V) (z : List (Lot V)) :=
  sumOn z (fun t => if t.side o then 0 else t.amount)
def homeAmount (o : V) (z : List (Lot V)) :=
  sumOn z (fun t => if t.side o then t.amount else 0)
def quota (vs : List V) (p y : V → Rat) := sumOn vs (fun v => p v*y v)
def fundCost (F : Fund V) (c : Edge V → Rat) := sumOn F (fun e => e.2*c e.1)

theorem balance (o : V) (z : List (Lot V)) :
    amount z = awayAmount o z+homeAmount o z := by
  unfold amount awayAmount homeAmount;rw [←sumOn_add]
  apply sumOn_congr;intro t _;split <;> grind

theorem inside_iff (vs : List V) (C S : Side V) :
    inside vs C S=true ↔ ∀ v ∈ vs, C v=true → S v=true := by
  unfold inside
  rw [List.all_eq_true]
  constructor
  · intro h x m;have := h x m;grind
  · intro h x m;have := h x m;grind

structure RootCuts (vs : List V) (o : V) (F : Fund V) (y : V → Rat) : Prop where
  nn : funded F
  cov : ∀ v ∈ vs, 0 ≤ y v ∧ y v ≤ 1
  crosses : ∀ C : Side V, C o=false → ∀ v ∈ vs, C v=true → 2*y v ≤ Payment.mass C F

structure Budget (vs : List V) (o : V) (z : List (Lot V)) (p : V → Rat) (lam : Rat) : Prop where
  nn : ∀ t ∈ z, 0 ≤ t.amount
  localBound : ∀ S, S o=false → debt vs z S ≤ lam*region vs p S

variable {vs : List V} {o : V} {F : Fund V} {y p : V → Rat} {z : List (Lot V)}
    {lam : Rat} {cost : Edge V → Rat}

theorem compare_load (positive : funded F)
    (safe : ∀ a ∈ F, load z a.1 ≤ cost a.1) :
    sumOn z (fun t => t.amount*Payment.mass t.side F) ≤ fundCost F cost := by
  simp only [Payment.mass,←sum_left]
  rw [commute z F (fun t a => t.amount*cash t.side a)]
  apply sumOn_mono
  intro e m
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (safe _ m) (positive _ m))
  rw [load,←sum_left]
  apply sumOn_mono;intro t _
  unfold cash useOn;split <;> grind

theorem peak (Y : V → Rat) (vs : List V) (S : Side V) (m : ∃ v ∈ vs, S v=true) :
    ∃ v ∈ vs, S v=true ∧ ∀ u ∈ vs, S u=true → Y u ≤ Y v := by
  obtain ⟨x,u,k⟩ := m
  let q := fun v => -Y v
  have e : cheapest q x (vs.filter S) ∈ vs.filter S := by
    rcases List.mem_cons.mp (cheapest_mem q x (vs.filter S)) with h|t
    · rw [h];exact List.mem_filter.mpr ⟨u,k⟩
    · exact t
  refine ⟨_,(List.mem_filter.mp e).1,(List.mem_filter.mp e).2,?_⟩
  intro a h t
  have := cheapest_le q x (vs.filter S) (.tail _ (List.mem_filter.mpr ⟨h,t⟩))
  unfold q at *;grind

variable [DecidableEq V]
def lowerSide (o : V) (y : V → Rat) (s : Rat) : Side V :=
  fun v => decide (v≠o ∧ y v ≤ clamp s)
def inclusion (vs : List V) (o : V) (y : V → Rat) (t : Lot V) (s : Rat) :=
  if inside vs t.side (lowerSide o y s) then t.amount else 0
noncomputable def shiftY (vs : List V) (y : V → Rat) := shift (vs.map y)

omit [DecidableEq V] in
theorem mean_y (f : RootCuts vs o F y) {v : V} (h : v ∈ vs) :
    (shiftY vs y).mean (toss (y v))=y v :=
  shift_exact _ (List.mem_map.mpr ⟨_,h,rfl⟩) (f.cov _ h).1 (f.cov _ h).2

theorem one_lot (f : RootCuts vs o F y) (t : Lot V) (n : 0 ≤ t.amount) :
    (if t.side o then 0 else t.amount) * 2 ≤
      t.amount * Payment.mass t.side F + (shiftY vs y).mean (inclusion vs o y t)*2 := by
  let a := shiftY vs y
  have u := Rat.mul_nonneg n (mass_nn t.side f.nn)
  by_cases r : t.side o=true
  · have b : 0 ≤ a.mean (inclusion vs o y t) := by
      apply a.lo;intro s;unfold inclusion;split <;> grind
    rw [ite_eq_left r];unfold a at b;grind
  · rw [ite_eq_right r]
    by_cases b : ∃ v ∈ vs, t.side v=true
    · obtain ⟨v,m,k,h⟩ := peak y vs t.side b
      have q := Rat.mul_le_mul_of_nonneg_left (f.crosses _ (by grind : t.side o=false) v m k) n
      have low (s : Rat) : t.amount-toss (y v) s*t.amount ≤ inclusion vs o y t s := by
        unfold toss inclusion
        split
        · split <;> grind
        · next e =>
          have x : inside vs t.side (lowerSide o y s)=true := by
            apply (inside_iff ..).mpr;intro w l j
            have := h w l j
            unfold lowerSide;grind
          rw [ite_eq_left x];grind
      have z := a.mono low
      rw [a.sub,a.const,a.right,mean_y f m] at z
      unfold a at z;grind
    · have id : inclusion vs o y t = (fun _ => t.amount) := by
        funext s
        exact ite_eq_left ((inside_iff ..).mpr (fun x m k => False.elim (b ⟨x,m,k⟩)))
      rw [id,(shiftY vs y).const];grind

theorem missing (f : RootCuts vs o F y) (zero : p o=0) :
    (shiftY vs y).mean (fun s => region vs p (lowerSide o y s)) = sumOn vs p - quota vs p y := by
  let a := shiftY vs y
  unfold region
  rw [←sum_mean a vs (fun v s => if lowerSide o y s v then p v else 0)]
  have one (v : V) (m : v ∈ vs) :
      a.mean (fun s => if lowerSide o y s v then p v else 0)=p v+(-1)*(p v*y v) := by
    have val (s : Rat) : (if lowerSide o y s v then p v else 0) = p v-p v*toss (y v) s := by
      unfold lowerSide toss;by_cases eq : v=o <;> grind
    rw [a.same val,a.sub,a.const,a.scale,mean_y f m];grind
  rw [sumOn_congr _ one,sumOn_add,sum_left,quota];grind

theorem d2 (f : RootCuts vs o F y) (zero : p o=0) (valid : Budget vs o z p lam)
    (safe : ∀ e ∈ F, load z e.1 ≤ cost e.1) :
    awayAmount o z ≤ fundCost F cost/2 + lam*(sumOn vs p-quota vs p y) := by
  let a := shiftY vs y
  have localDebt (s : Rat) : debt vs z (lowerSide o y s) ≤ lam*region vs p (lowerSide o y s) :=
    valid.localBound _ (by simp [lowerSide])
  have b := a.mono localDebt
  rw [a.scale,missing f zero] at b
  have u := sumOn_mono z (fun t h => one_lot f t (valid.nn t h))
  rw [sum_scale,sumOn_add,sum_scale,sum_mean a z (inclusion vs o y)] at u
  have e := compare_load f.nn safe
  change a.mean (fun s => sumOn z (fun t => inclusion vs o y t s)) ≤ _ at b
  unfold awayAmount
  grind

end Offline2087.Quota
