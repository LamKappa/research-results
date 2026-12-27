import Candidate.Offline2087.ClassFlow
import Candidate.Offline2087.JointPrices

/-! Sum (7) once per physical edge and channel, with *one* tree on every column. -/
namespace Offline2087.Tax
open OnlineRTSP OnlineRTSP.Network Price
open Tail (t₀ t₁ t₂ cov rentAt T R)
variable {V : Type}

def sum4 (f : Nat → Rat) := f 0 + f 1 + f 2 + f 3
def before (Z : Nat → Edge V → Rat) (j : Nat) (e : Edge V) :=
  sum4 (fun i => if j<i then 0 else Z i e)
def beyond (Z : Nat → Edge V → Rat) (j : Nat) (e : Edge V) :=
  sum4 (fun i => if j<i then Z i e else 0)
def rowFee (Z : Nat → Edge V → Rat) (X : V → Column) (j : Nat) (e : Edge V) (v : V) :=
  portFee (before Z j) (beyond Z j) (EU (fun x => X x j) j) (LU (fun x => X x j) j) e v
def colFee (Z : Nat → Edge V → Rat) (X : V → Column) (j : Nat) :=
  edgeFee (before Z j) (beyond Z j) (EU (fun x => X x j) j) (LU (fun x => X x j) j)

theorem row_identity (Z : Nat → Edge V → Rat) (X : V → Column) (e : Edge V) (v : V) :
    sum4 (fun i => Z i e * dPrice i (X v)) = -2*sum3 (fun j => rowFee Z X j e v) := by
  simp only [sum4,charge_def,sum3,rowFee,portFee,before,beyond,EU,LU]
  simp (config:={decide:=true}) only
  grind

theorem col_identity (Z : Nat → Edge V → Rat) (X : V → Column) (e : Edge V) :
    sum4 (fun i => Z i e * ((dPrice i (X e.1)+dPrice i (X e.2))/2)) =
      -sum3 (fun j => colFee Z X j e) := by
  have a := row_identity Z X e e.1
  have b := row_identity Z X e e.2
  simp only [sum4,sum3,colFee,edgeFee,rowFee] at *
  grind

theorem sum4_mono {f h : Nat → Rat} (a : ∀ i ≤ 3, f i ≤ h i) : sum4 f ≤ sum4 h := by
  have := a 0 (by decide);have := a 1 (by decide)
  have := a 2 (by decide);have := a 3 (by decide)
  unfold sum4;grind

def capped (i : Nat) (x y : Column) (v : Rat) :=
  ∃ k ≤ i, ∃ l ≤ i, ∃ mode : Nat,
    v ≤ discount i mode * quote i k l (values x) (values y)

theorem one_edge (Z : Nat → Edge V → Rat) (X : V → Column) (e : Edge V)
    (A : Nat → Edge V → Rat) (nn : ∀ i ≤ 3, 0 ≤ Z i e)
    (x : ordered (X e.1)) (y : ordered (X e.2))
    (bound : ∀ i ≤ 3, capped i (X e.1) (X e.2) (A i e)) :
    sum4 (fun i => Z i e*A i e) ≤
      sum4 (fun i => Z i e*(rentAt i+cov))-sum3 (fun j => colFee Z X j e) := by
  have h (i : Nat) (hi : i ≤ 3) : Z i e*A i e ≤
      Z i e*(rentAt i + (dPrice i (X e.1)+dPrice i (X e.2))/2 + cov) := by
    obtain ⟨k,hk,l,hl,m,v⟩ := bound i hi
    exact Rat.mul_le_mul_of_nonneg_left
      (Rat.le_trans v (price_bound_all _ _ x y hi hk hl m)) (nn _ hi)
  have a := sum4_mono h
  rw [Rat.sub_eq_add_neg,←col_identity]
  unfold sum4 at *
  grind

def β : Nat → Rat
  | 0 => t₀
  | 1 => t₁-t₀
  | 2 => t₂-t₁
  | 3 => 1-t₂
  | _ => 0

theorem β_bill : sum4 (fun i => β i*(rentAt i+cov)) = R+cov := by decide +kernel

theorem combined_tax : toll 0+toll 1+toll 2 = T := by decide +kernel

def exposure (l : Graph V) (Z A : Nat → Edge V → Rat) (w : Edge V → Rat) :=
  sumOn l (fun e => sum4 (fun i => Z i e*A i e)*w e)

theorem sum4_bill (l : Graph V) (Z : Nat → Edge V → Rat) (p : Nat → Rat) (w : Edge V → Rat) :
    sumOn l (fun e => sum4 (fun i => Z i e*p i)*w e) =
      sum4 (fun i => pay l (Z i) w * p i) := by
  induction l with
  | nil =>
    change (0:Rat) = 0*p 0+0*p 1+0*p 2+0*p 3
    grind
  | cons e l ih =>
    change _ + sumOn l _ = _
    rw [ih]
    simp only [sum4,pay,sumOn,List.foldr_cons]
    grind

theorem sum3_bill (l : Graph V) (f : Nat → Edge V → Rat) (w : Edge V → Rat) :
    sumOn l (fun e => sum3 (fun j => f j e)*w e) =
      sum3 (fun j => pay l (f j) w) := by
  induction l with
  | nil =>
    change (0:Rat) = 0+0+0
    grind
  | cons e l ih =>
    change _ + sumOn l _ = _
    rw [ih]
    simp only [sum3,pay,sumOn,List.foldr_cons]
    grind

variable [DecidableEq V] {vs roots : List V} {r : V} {l : Graph V}
    {w : Edge V → Rat} {Z A : Nat → Edge V → Rat} {X : V → Column}

theorem sum_bound (valid : ∀ j < 3,
      Data vs roots l (before Z j) (beyond Z j) (fun x => X x j))
    (root : r ∈ roots) (incl : roots ⊆ vs) (nd : vs.Nodup)
    (order : ∀ x ∈ vs, ordered (X x))
    (fees : ∀ e, Within vs e → 0 ≤ w e)
    (positive : ∀ e ∈ l, ∀ i ≤ 3, 0 ≤ Z i e)
    (cap : ∀ i ≤ 3, pay l (Z i) w ≤ β i)
    (rows : ∀ e ∈ l, ∀ i ≤ 3, capped i (X e.1) (X e.2) (A i e)) :
    exposure l Z A w ≤ R+cov-T*sumOn (rootedForest vs roots r w) w := by
  let M := sumOn (rootedForest vs roots r w) w
  have tax (j : Nat) (hj : j<3) :
      M*toll j ≤ pay l (colFee Z X j) w :=
    rooted_payment (valid _ hj) hj root incl nd fees
  have debt : M*T ≤ sum3 (fun j => pay l (colFee Z X j) w) := by
    have := tax 0 (by decide);have := tax 1 (by decide);have := tax 2 (by decide)
    rw [←combined_tax];unfold sum3;grind
  have rent : sum4 (fun i => pay l (Z i) w*(rentAt i+cov)) ≤ R+cov := by
    rw [←β_bill]
    apply sum4_mono
    intro i hi
    apply Rat.mul_le_mul_of_nonneg_right (cap i hi)
    match i with
    | 0 | 1 | 2 | 3 => decide +kernel
    | _+4 => omega
  have each (e) (m : e ∈ l) :
      sum4 (fun i => Z i e*A i e)*w e + sum3 (fun j => colFee Z X j e)*w e ≤
      sum4 (fun i => Z i e*(rentAt i+cov))*w e := by
    have loc := (valid 0 (by decide)).loc e m
    have p := one_edge Z X e A (positive e m) (order _ loc.1) (order _ loc.2) (rows _ m)
    have := Rat.mul_le_mul_of_nonneg_right p (fees e loc)
    grind
  have result := sumOn_mono l each
  rw [sumOn_add,sum3_bill,sum4_bill] at result
  change exposure l Z A w ≤ R+cov-T*M
  unfold exposure
  grind

end Offline2087.Tax
