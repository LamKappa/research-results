module

public import OFT.Insert
public import OFT.Failures

/-! Lemma 4 for arbitrary real parameters and arbitrary other jobs.
The prior service in the reference run is allowed to be fractional. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset Role
open scoped Classical

variable {ι : Type} [Fintype ι] {x r d z c : ℝ}

/-- The four alternatives agree except for the stated choices on
Y and Z. The job indices, release times and public information are fixed.
The two earlier jobs may already have received any amount of service. -/
structure Three (ι : Type) [Fintype ι] (x r d z : ℝ) where
  key : Role ↪ ι
  R : ι → ℝ
  P : Bool → Bool → ι → ℝ
  A : Bool → Bool → Run ι
  rn : ∀ i, 0 ≤ R i
  pos : ∀ a b i, 0 < P a b i
  ok : ∀ a b, Attempt false R (P a b) (A a b)
  blind : ∀ a b t, Reports (A true true) (A a b) t → ∀ i, (A true true).y i t = (A a b).y i t
  fixed : ∀ a b i, i ≠ key Y → i ≠ key Z → P true true i = P a b i
  leftX : x ≤ P true true (key X) - (A true true).y (key X) (R (key Z))
  leftY : ∀ a b, P a b (key Y) = (A true true).y (key Y) (R (key Z)) + yLeft r d a
  sizeZ : ∀ a b, P a b (key Z) = zSize z b

namespace Three
variable (G : Three ι x r d z)

def T := G.R (G.key Z)
def S : Service := fun a b i v =>
  (G.A a b).y (G.key i) (G.T+v) - (G.A a b).y (G.key i) G.T

theorem adds (a b : Bool) (i : Role) (v : ℝ) :
    (G.A a b).y (G.key i) (G.T+v) = (G.A a b).y (G.key i) G.T + G.S a b i v := by
  unfold S;ring

theorem zeroZ (a b : Bool) : (G.A a b).y (G.key Z) G.T = 0 :=
  (G.ok a b).service.start _ _ le_rfl

theorem compare (m : Margins x r d z c) (a b : Bool) (v : ℝ)
    (hy : a = false → G.S true true Y v < r) (hz : b = false → G.S true true Z v < z) :
    ∀ i, (G.A true true).y i (G.T+v) = (G.A a b).y i (G.T+v) := by
  apply no_difference (G.ok true true) (G.ok a b) G.rn (G.pos _ _) (G.pos _ _) (G.blind a b) _
  intro i hne
  by_cases h : i = G.key Y
  · subst i
    rw [G.leftY,G.leftY,G.adds]
    cases a with
    | true => exact False.elim (hne ((G.leftY ..).trans (G.leftY ..).symm))
    | false => simp only [T,yLeft,ite_true,Bool.false_eq_true,ite_false];constructor <;> linarith [hy rfl,m.dp]
  by_cases h' : i = G.key Z
  · subst i
    rw [G.sizeZ,G.sizeZ,G.adds,G.zeroZ]
    cases b with
    | true => exact False.elim (hne ((G.sizeZ ..).trans (G.sizeZ ..).symm))
    | false => simp only [zSize,ite_true,Bool.false_eq_true,ite_false];constructor <;> linarith [hz rfl,m.zp]
  exact False.elim (hne (G.fixed _ _ _ h h'))

theorem same_start (m : Margins x r d z c) (a b : Bool) (i : ι) :
    (G.A true true).y i G.T = (G.A a b).y i G.T := by
  have hr : 0 < r := by linarith [m.r_c,m.cn]
  simpa only [add_zero] using G.compare m a b 0
    (fun _ => by simpa [S] using hr) (fun _ => by simpa [S] using m.zp) i

theorem response (m : Margins x r d z c) : Response r z G.S := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b i v hv
    exact sub_nonneg.mpr ((G.ok a b).service.mono _ (le_add_of_nonneg_right hv))
  · intro a b i v w hv
    exact sub_le_sub_right ((G.ok a b).service.mono _ (add_le_add le_rfl hv)) _
  · intro a b v hv
    have he := (G.ok a b).service.subcap (le_add_of_nonneg_right (a:=G.T) hv) (univ.map G.key)
    rw [sum_map,role_sum,add_sub_cancel_left] at he
    exact he
  · intro a b v _ hy hz i
    rw [S,S,G.compare m a b v hy hz,G.same_start m a b]

def oldJob (i : Bool) : Role := if i then Y else X
def oldR (i : Bool) := G.R (G.key (oldJob i))
def oldP (a : Bool) (i : Bool) := G.P a true (G.key (oldJob i))

/-- The promises apply to the original releases and sizes of X and Y. -/
structure Promised (G : Three ι x r d z) (c : ℝ) : Prop where
  short : ∃ B, Feasible G.oldR (G.oldP false) B ∧ (∃ i, B.C i ≤ G.T) ∧
    ∀ i, B.C i ≤ G.T+(x+r)
  long : ∃ B, Feasible G.oldR (G.oldP true) B ∧ ∃ i, B.C i ≤ G.T+c

theorem offline (m : Margins x r d z c) (h : G.Promised c) (a b : Bool) :
    ∃ B, Feasible (plus G.oldR G.T) (plus (G.oldP a) (zSize z b)) B ∧
      (B.jobs (plus G.oldR G.T) (G.T + cutoff x r z c a b)).card ≤ 1 := by
  have ht : 0 ≤ G.T := G.rn _
  have hz : 0 < zSize z b := by unfold zSize;split <;> linarith [m.zp]
  cases a with
  | true =>
    obtain ⟨B,hb,he⟩ := h.long
    have hw := after_one hb ht (le_add_of_nonneg_right m.cn) hz he
    rw [add_assoc] at hw
    exact hw
  | false =>
    obtain ⟨B,hb,he,hf⟩ := h.short
    cases b with
    | true => exact after_both hb ht (le_add_of_nonneg_right (m.zp.trans m.zw).le) hz hf
    | false => exact after_one hb ht le_rfl hz he

theorem L4 (m : Margins x r d z c) (h : G.Promised c) :
    ∃ a b : Bool, ∃ t : ℝ, 0 < t ∧ t ≤ 2*z+c ∧
      (∀ i : Role, 1/2 ≤ G.P a b (G.key i) - (G.A a b).y (G.key i) (G.T+t)) ∧
      ∃ B, Feasible (plus G.oldR G.T) (plus (G.oldP a) (zSize z b)) B ∧
        (B.jobs (plus G.oldR G.T) (G.T+t)).card ≤ 1 := by
  obtain ⟨a,b,hh⟩ := m.choose (G.response m)
  obtain ⟨hx,hy,hz⟩ := hh
  obtain ⟨hl,hu⟩ := m.bounds a b
  refine ⟨a,b,_,hl,hu,?_,G.offline m h a b⟩
  intro i
  rw [G.adds,←G.same_start m a b]
  cases i with
  | X =>
    rw [← G.fixed a b _ (by simp) (by simp)]
    have h0 : x ≤ G.P true true (G.key X) - (G.A true true).y (G.key X) G.T := G.leftX
    linarith only [h0,hx]
  | Y =>
    rw [G.leftY]
    unfold T at *
    linarith only [hy]
  | Z =>
    rw [G.sizeZ,G.zeroZ,zero_add]; exact hz

end Three
end OFT.Pair
