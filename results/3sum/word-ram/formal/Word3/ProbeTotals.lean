import Word3.ProbeReadout

/-! Pay for the entire finite row menu at every prefix, even after the
first accepted trial. A separate fixed multiplicative constant depends
on p and the rank order. Charges are still in directory events. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

open Finset

def menuFactor (p : ℕ) := (p * p^(2*(2*rankOrder)))^2
variable [Fact p.Prime] {b : Fixed p (25*m)} {α : Type} [DecidableEq α]
    {m₀ v κ n w : ℕ} (X : Rank.Data α p m₀)

theorem menu_count (h : Grid p m a z) (hm : m₀ ≤ z) :
    Fintype.card (Rank.Index p m₀ (2*rankOrder)) ≤ menuFactor p * z^2 := by
  have hx := (Fact.out : Nat.Prime p).pos
  have hu : Rank.fieldSizeTarget p m₀ (2*rankOrder) ≤ p^(2*(2*rankOrder)) * z := by
    apply max_le
    · exact h.large.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hx))
    · exact Nat.mul_le_mul_left _ hm
  have hp := (Rank.degree_upper p m₀ (2*rankOrder)).trans (Nat.mul_le_mul_left _ hu)
  rw [←mul_assoc] at hp
  rw [Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,
    ←sq,menuFactor,←mul_pow]
  exact Nat.pow_le_pow_left hp _

def menuWork (b : Fixed p (25*m)) (a : ℕ) (X : Rank.Data α p m₀) :=
  ∑ u : Fin (tailRows p m a), ∑ i : Rank.Index p m₀ (2*rankOrder), sweep b a X u.val i

theorem all_trials (h : Grid p m a z) (hb : Ready b) (hx : Input X z) :
    menuWork b a X ≤ menuFactor p * z^29369411 := by
  have hn := menu_count h hx.dimension
  have he (u : Fin (tailRows p m a)) (_ : u ∈ univ) :
      (∑ i : Rank.Index p m₀ (2*rankOrder), sweep b a X u.val i) ≤
      menuFactor p * z^29369410 := by
    have h1 := sum_le_card_nsmul univ _ _ (fun i _ =>
      paid_trial X h hb hx u.isLt i)
    rw [card_univ,smul_eq_mul] at h1
    refine (h1.trans (Nat.mul_le_mul_right _ hn)).trans_eq ?_
    rw [mul_assoc,←pow_add,show 2+29369408=29369410 by decide]
  have hu := sum_le_card_nsmul _ _ _ he
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at hu
  have ht := h.rows.2.2.trans h.floor_size.le
  refine (hu.trans (Nat.mul_le_mul_right _ ht)).trans_eq ?_
  rw [mul_left_comm,←pow_succ']

def carryTrials (b : Fixed p (25*m)) (a : ℕ) (x : Instance) (κ n : ℕ) :=
  ∑ q : Carry.Pattern (Scale.internal κ n),
    menuWork b a (Rank.signedData p x (Scale.base κ) (n^κ) q)

theorem all_carries (cfg : Scale.Settings κ p m a) (hb : Ready b) (hn : Scale.cutoff κ m a ≤ n)
    {x : Instance} (hx : Admissible x n κ w) :
    carryTrials b (a*Scale.outer m a n) x κ n ≤
      menuFactor p * (Scale.root m a (Scale.outer m a n)) ^ 29369412 := by
  have hg := grid_of_settings cfg hn
  have h1 : 1 < n := (le_max_left _ _ : 2 ≤ Scale.cutoff κ m a).trans hn
  have he (q : Carry.Pattern (Scale.internal κ n)) (_ : q ∈ univ) :=
    all_trials _ hg hb (signed_input cfg hn hx q)
  have hu := sum_le_card_nsmul _ _ _ he
  rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,smul_eq_mul] at hu
  have ht := Scale.carries κ h1 (Scale.large_fit cfg hn)
  refine (hu.trans (Nat.mul_le_mul_right _ ht)).trans_eq ?_
  rw [mul_left_comm,←pow_succ']

theorem signed_pruned (cfg : Scale.Settings κ p m a) (hb : Ready b) (hn : Scale.cutoff κ m a ≤ n)
    {x : Instance} (hx : Admissible x n κ w) (q : Carry.Pattern (Scale.internal κ n)) :
    expansion b (retained b (a*Scale.outer m a n) x (Scale.base κ) (n^κ) q) ≤
      (Scale.root m a (Scale.outer m a n)) ^ 29369406 :=
  retained_work b _ _ _ _ (grid_of_settings cfg hn) hb q (signed_input cfg hn hx q)

end Word3.Probe.Axes
