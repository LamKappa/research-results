import BOne.TrialPrice

/-! Iteration with the three batched checks. The initial, middle and
tail phases all call the same engine. Empty auxiliary correction sets
are legitimate and do not consume an extra score scan. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 12288
set_option maxRecDepth 8192
noncomputable section
namespace BOne.Preview
open Word3.Rank
open BOne.Size (Engine Exact high middle rest LH)
variable {p d m s k : ℕ} [Fact p.Prime]
variable (D : Data ℤ p d) (R : Engine p m s)

def headRows (k : ℕ) : (h : ℕ) → h ≤ high m s → Plan p d h 0
  | 0, _ => Plan.empty p d
  | h+1, hh =>
    let a := headRows k h (by omega)
    a.highStep (chooseRow p d (2*k) (firstChecks D a R k hh (Nat.zero_le _)))

def siteRows (k : ℕ) : (l : ℕ) → l ≤ middle m s → Plan p d (high m s) l
  | 0, _ => headRows D R k (high m s) le_rfl
  | l+1, hl =>
    let a := siteRows k l (by omega)
    a.lowStep (chooseRow p d (2*k) (nextChecks D a R k le_rfl hl))

def colorRows (k : ℕ) : (t : ℕ) → t ≤ rest m s → Prefix p d m s t
  | 0, _ => siteRows D R k (middle m s) le_rfl
  | t+1, ht =>
    let a := colorRows k t (by omega)
    a.lowStep (chooseRow p d (2*k) (endChecks D R k t ht a))

theorem head_eq (he : Exact R) (hk : 0 < k) (h : ℕ) (hh : h ≤ high m s) :
    headRows D R k h hh = D.leading k h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [headRows,Data.leading]
    rw [ih (by omega),first_eq D _ R he hk]
    rfl

theorem site_eq (he : Exact R) (hk : 0 < k) (l : ℕ) (hl : l ≤ middle m s) :
    siteRows D R k l hl = D.middle k (high m s) l := by
  induction l with
  | zero => exact head_eq D R he hk _ _
  | succ l ih =>
    rw [siteRows,Data.middle]
    rw [ih (by omega),next_eq D _ R he hk]
    rfl

theorem color_eq (he : Exact R) (hk : 0 < k) (hz : Small D m s k)
    {E : Type} {a : ℕ} (S : Returns E p d a) (hs : S.items = ∅) (t : ℕ) (ht : t ≤ rest m s) :
    colorRows D R k t ht = (D.finish k (high m s) (middle m s) S t).1 := by
  induction t with
  | zero => exact site_eq D R he hk _ _
  | succ t ih =>
    let q := D.finish k (high m s) (middle m s) S t
    have hb : q.2.items = ∅ := by
      have hq := (D.finish_nested S k (high m s) (middle m s) t).2.2
      unfold q
      rw [hq]
      simp [Returns.restrict,hs]
    rw [colorRows,Data.finish]
    rw [ih (by omega),end_eq D R he hk hz ht (prefix_extends D S k m s t) q.2 hb]
    rfl

end BOne.Preview

namespace BOne.Size
open BOne.Preview Word3 Word3.Rank Word3.Carry
variable {p d m s k n q B κ w : ℕ} [Fact p.Prime] {x : Instance}

def sampled (R : Engine p m s) (x : Instance) (k B n κ : ℕ) (c : Pattern d) :=
  let D := signedData p x B (n^κ) c
  tags D (colorRows D R k (rest m s) le_rfl)

theorem Input.sampled_eq (h : Input x p m s q n k B κ d w)
    {R : Engine p m s} (he : Exact R) (c : Pattern d) :
    sampled R x k B n κ c = selected p m s k n B κ x c := by
  let D := signedData p x B (n^κ) c
  have t : Small D m s k := ⟨h.buckets c⟩
  unfold sampled
  dsimp only
  rw [color_eq D R he h.pos t (empty p d c) rfl]
  rfl

end BOne.Size
