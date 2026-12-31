import BOne.LateSum
import Word3.RankObserved

/-! Recover every histogram for the third projection score with separate
source indicators. Supply the same type histogram on both sides of
each trial inequality. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 6900
namespace BOne.Preview
open Finset Word3.Rank
open BOne.Size (Engine Exact high middle rest LH)
variable {p m s h l d k t : ℕ} [Fact p.Prime]

abbrev Respond (p h : ℕ) := ℤ → Dig p h → (ℤ → ℤ) → (ℤ → ℤ) → ℤ
variable (D : Data ℤ p d) (P : Plan p d h l) (R : Engine p m s)

def observed (k : ℕ) (f : Respond p h) : Data.Histogram ℤ p d k h :=
  fun c u z v => (f c u (Data.indicator D.x z v.1) (Data.indicator D.y z v.2)).toNat

def bill (k : ℕ) (f : Respond p h) := D.assemble (observed D k f)

theorem bill_ok (hk : 0 < k) (f : Respond p h)
    (hf : ∀ c ∈ D.target, ∀ u a b, f c u a b = sumAt D P c u a b) :
    bill D k f = D.cert P k := by
  apply Data.assemble_of_readout _ P hk
  intro c hc u z v
  unfold observed
  rw [hf c hc]
  change ((D.weighted P c u _ _).toNat : ℤ) = _
  rw [←D.pairHistogram_indicator,Int.toNat_natCast]

def zeroCost (k : ℕ) (hh : h ≤ high m s) (hl : l ≤ middle m s) :=
  bill D k (early D P R (stretch p m s hh hl))

theorem zeroCost_eq (he : Exact R) (hk : 0 < k) (hh : h ≤ high m s) (hl : l ≤ middle m s) :
    zeroCost D P R k hh hl = D.cert P k :=
  bill_ok D P hk _ (fun c _ => early_ok D P R _ he rfl c)

def tintCost (k : ℕ) (t : ℕ) (ht : t ≤ rest m s) (Q : Prefix p d m s t) :=
  bill D k (late D Q R (dense p m s ht) (p^k))

theorem tintCost_eq (he : Exact R) (hk : 0 < k) {Q : Prefix p d m s t}
    (h0 : Small D m s k) (ht : t ≤ rest m s)
    (hq : Extends (m:=m) (s:=s) (t:=t) D k Q) :
    tintCost D R k t ht Q = D.cert Q k :=
  bill_ok D Q hk _ fun c hc u a b =>
    (late_ok D Q R _ he (small_preserved D h0 ht hq) c hc u a b).1

def firstChecks (k : ℕ) (hh : h+1 ≤ high m s) (hl : l ≤ middle m s) :
    Checks (Index p d (2*k)) :=
  let q := fun i => P.highStep (menu p d (2*k) i)
  ⟨⟨p,1,D.byLengths P,fun i => D.byLengths (q i)⟩,
    ⟨p^k,p,D.byTypes P k,fun i => D.byTypes (q i) k⟩,
    ⟨p^(2*k),p,zeroCost D P R k (by omega) hl,fun i => zeroCost D (q i) R k hh hl⟩⟩

theorem first_eq (he : Exact R) (hk : 0 < k) (hh : h+1 ≤ high m s) (hl : l ≤ middle m s) :
    firstChecks D P R k hh hl = D.highChecks P k := by
  simp only [firstChecks,Data.highChecks,Data.byLengths_eq,Data.byTypes_eq _ _ hk,
    zeroCost_eq D _ R he hk]

def nextChecks (k : ℕ) (hh : h ≤ high m s) (hl : l+1 ≤ middle m s) :
    Checks (Index p d (2*k)) :=
  let q := fun i => P.lowStep (menu p d (2*k) i)
  ⟨⟨p,1,D.byLengths P,fun i => D.byLengths (q i)⟩,
    ⟨p^k,p,D.byTypes P k,fun i => D.byTypes (q i) k⟩,
    ⟨p^k,1,zeroCost D P R k hh (by omega),fun i => zeroCost D (q i) R k hh hl⟩⟩

theorem next_eq (he : Exact R) (hk : 0 < k) (hh : h ≤ high m s) (hl : l+1 ≤ middle m s) :
    nextChecks D P R k hh hl = D.middleChecks P k := by
  simp only [nextChecks,Data.middleChecks,Data.byLengths_eq,Data.byTypes_eq _ _ hk,
    zeroCost_eq D _ R he hk]

def endChecks (k t : ℕ) (ht : t+1 ≤ rest m s) (Q : Prefix p d m s t) :
    Checks (Index p d (2*k)) :=
  let q := fun i => Q.lowStep (menu p d (2*k) i)
  ⟨⟨p,1,D.byLengths Q,fun i => D.byLengths (q i)⟩,⟨p,1,0,fun _ => 0⟩,
    ⟨p^k,1,tintCost D R k t (by omega) Q,fun i => tintCost D R k (t+1) ht (q i)⟩⟩

theorem end_eq (he : Exact R) (hk : 0 < k) (hz : Small D m s k) {Q : Prefix p d m s t}
    (ht : t+1 ≤ rest m s) (hq : Extends (m:=m) (s:=s) (t:=t) D k Q)
    {E : Type} {a : ℕ} (S : Returns E p d a) (hs : S.items = ∅) :
    endChecks D R k t ht Q = D.tailChecks Q S k := by
  have h (i : Index p d (2*k)) :=
    tintCost_eq D R he hk hz ht (trial_extends D hq (menu p d (2*k) i))
  simp only [endChecks,Data.tailChecks,Data.byLengths_eq,h,
    tintCost_eq D R he hk hz (show t ≤ rest m s by omega) hq,
    Returns.total,Returns.trial,retained,hs,filter_empty,sum_empty]

end BOne.Preview
