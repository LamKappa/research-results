import Word3.ProbePipeline
import Word3.ProbeLabels
import Word3.Schedule

/-! Instantiate the event bounds on the same signed input, canonical
carry pattern and dimensions as the source terminal. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

open Carry
variable {κ n t w : ℕ} {x : Instance}

theorem grid_of_settings (cfg : Scale.Settings κ p m a) (hn : Scale.cutoff κ m a ≤ n) :
    Grid p m (a*Scale.outer m a n) (Scale.root m a (Scale.outer m a n)) := by
  refine ⟨cfg.block,cfg.minP,?_,Scale.root_eq _ _ _⟩
  have hu : 1 < Scale.unit m a := Nat.one_lt_pow
    (Nat.mul_ne_zero cfg.mpos.ne' cfg.chosen.ne') (by decide)
  have hs := Nat.one_lt_pow (n:=Scale.reserve) (by decide) hu
  have hx : (Scale.unit m a ^ Scale.reserve)^Scale.reserve ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hv : Scale.reserve ≤ Scale.outer m a n :=
    (Nat.pow_le_pow_iff_right hs).mp (hx.trans (Nat.le_pow_clog hs _))
  exact ((by decide : 58 ≤ Scale.reserve).trans hv).trans (Nat.le_mul_of_pos_left _ cfg.chosen)

variable [Fact p.Prime]

theorem signed_input (cfg : Scale.Settings κ p m a) (hn : Scale.cutoff κ m a ≤ n)
    (hx : Admissible x n κ w) (q : Pattern (Scale.internal κ n)) :
    Input (Rank.signedData p x (Scale.base κ) (n^κ) q)
      (Scale.root m a (Scale.outer m a n)) := by
  have h₁ : 1 < n := (le_max_left _ _ : 2 ≤ Scale.cutoff κ m a).trans hn
  have hf := Scale.large_fit cfg hn
  have hB := Scale.base_ge κ
  have hP := cfg.big
  have hd := (Scale.digit_limits κ h₁).2.1
  have hw : Scale.internal κ n < 2^Scale.internal κ n := Nat.lt_pow_self (by decide)
  have hs := Rank.signed_sizes (p:=p) (b:=Scale.base κ) (m:=n^κ) hx q
  exact ⟨Rank.signed_valid hx (by omega) (by omega) hd q,
    ⟨hs.left.trans hf.enough,hs.right.trans hf.enough,hs.target.trans hf.enough⟩,
    hw.trans_le (Scale.carries κ h₁ hf)⟩

variable {b : Fixed p (25*m)}

theorem signed_trial (cfg : Scale.Settings κ p m a) (hb : Ready b) (hn : Scale.cutoff κ m a ≤ n)
    (hx : Admissible x n κ w) (q : Pattern (Scale.internal κ n))
    (ht : t+1 ≤ tailRows p m (a*Scale.outer m a n))
    (i : Rank.Index p (Scale.internal κ n+1) (2*rankOrder)) :
    sweep b (a*Scale.outer m a n) (Rank.signedData p x (Scale.base κ) (n^κ) q) t i ≤
      Scale.root m a (Scale.outer m a n)^29369408 :=
  paid_trial _ (grid_of_settings cfg hn) hb (signed_input cfg hn hx q) ht i

variable (b : Fixed p (25*m)) (a : ℕ) (x : Instance) (radix offset : ℕ) {d : ℕ}

def reports (q : Pattern d) :=
  startEvents b (candidate b a) (Rank.signedData p x radix offset q)
    (split p m a) rankOrder

theorem reports_valid (hp : 4 < p) (q : Pattern d) : (reports b a x radix offset q).Valid :=
  report_valid _ _ _ _ _ hp

def retained (q : Pattern d) :=
  trimmed b (candidate b a) (split p m a) rankOrder (tailRows p m a)
    x (Rank.signedData p x radix offset q)



theorem retained_work (h : Grid p m a z) (hb : Ready b) (q : Pattern d)
    (hx : Input (Rank.signedData p x radix offset q) z) :
    expansion b (retained b a x radix offset q) ≤ z^29369406 := by
  exact paid_pruned _ h hb hx le_rfl (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem retained_read (q : Pattern d) (j : Fin x.c) (e : Rank.Dig p (highRows p m a))
    (fa fb : ℤ → ℤ) :
    Cell (retained b a x radix offset q) fa fb (x.C j) (highMap p m a e).1 (highMap p m a e).2 =
    Word3.Zero.bilinear
      (Selected.part x p radix offset rankOrder (highRows p m a) (lowRows p m a)
        (tailRows p m a) (reports b a x radix offset) q j e) fa fb :=
  trimmed_bilinear b (candidate b a) (split p m a) rankOrder (tailRows p m a)
    x (Rank.signedData p x radix offset q) (x.C j) e fa fb

end Word3.Probe.Axes
