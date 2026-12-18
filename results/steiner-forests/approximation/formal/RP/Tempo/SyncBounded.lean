import RP.Tempo.SyncLaunch

namespace Tempo.Joint
open Finset QCode
def integerBelow (k : ℕ) (q : ℚ) :=
  ((Finset.range k).filter (fun i : ℕ => (i:ℚ)+1 ≤ q)).card

theorem integer_eq {k n : ℕ} {q : ℚ} (hn : n≤k)
    (hq : (n:ℚ) ≤ q ∧ q < (n:ℚ)+1) : integerBelow k q=n := by
  have he : (Finset.range k).filter (fun i : ℕ => (i:ℚ)+1≤q) = Finset.range n := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    constructor
    · intro h
      by_contra! e
      have hv : (n:ℚ) ≤ i := by exact_mod_cast e
      linarith only [h.2,hq.2,hv]
    intro h
    have hv : (i:ℚ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
    exact ⟨h.trans_le hn,hv.trans hq.1⟩
  rw [integerBelow,he,card_range]

theorem on_grid {k : ℕ} {q : ℚ} (h : 0 ≤ q) (e : q≤k) :
    (integerBelow k q:ℚ)=(q.floor:ℚ) := by
  have h1 := Rat.floor_le q
  have h2 := Rat.lt_floor_add_one q
  rw [Int.cast_add,Int.cast_one] at h2
  have h3 : 0 ≤ q.floor := by
    have he : (-1:ℚ)<(q.floor:ℚ) := by linarith only [h,h2]
    have hx : (-1:ℤ)<q.floor := by exact_mod_cast he
    omega
  have h4 : q.floor≤(k:ℤ) := by exact_mod_cast h1.trans e
  have hc : ((q.floor.toNat:ℕ):ℚ)=(q.floor:ℚ) := by exact_mod_cast Int.toNat_of_nonneg h3
  rw [integer_eq (n:=q.floor.toNat) (by omega) (by rw [hc];exact ⟨h1,h2⟩),hc]

theorem bounded_trim {a : ℚ} (h : a≤1) :
    (integerBelow (10^12) (max a 0/Rates.ε):ℚ)*Rates.ε=Rates.trim a := by
  have hp := Rates.eps_pos
  have hu : max a 0 / Rates.ε ≤ ((10^12:ℕ):ℚ) := by
    rw [div_le_iff₀ hp]
    apply (max_le h zero_le_one).trans
    norm_num [Rates.ε]
  rw [on_grid (div_nonneg (le_max_right ..) hp.le) hu,Rates.trim]
  by_cases e : 0 ≤ a
  · rw [max_eq_left e]
    have hn : 0 ≤ (((a/Rates.ε).floor):ℚ) := by
      rw [← on_grid (k:=10^12) (div_nonneg e hp.le) (by rw [max_eq_left e] at hu;exact hu)]
      positivity
    exact (max_eq_right (mul_nonneg hn hp.le)).symm
  have hf := (Rat.floor_le (a / Rates.ε)).trans (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge e) hp.le)
  rw [max_eq_right (le_of_not_ge e),max_eq_left (mul_nonpos_of_nonpos_of_nonneg hf hp.le)]
  rw [zero_div,show Rat.floor 0=0 by exact rfl,Int.cast_zero,zero_mul]

variable {I : Type} {m : I → Scale} {x : I → Word} {n : I → ℕ} {q : I → ℚ}

theorem Meter.integerBelow (h : Meter m x n) (hq : Ready m x q) :
    Ready m x (fun i => Joint.integerBelow (n i) (q i)) := by
  have ht : Ready m x (fun i => Finset.range (n i)) :=
    h.list.toSet.change fun _ => by ext;simp
  exact (ht.keep (fun i j => (j:ℚ)+1 ≤ q i) fun r _ ha _ =>
    (ha.coe.add (Ready.fixed _ _ 1)).ratLe (hq.via r)).card

theorem Ready.boundedTrim (h : Ready m x q) (he : ∀ i,q i≤1) :
    Ready m x (fun i => Rates.trim (q i)) :=
  let r := (h.ratMax (Ready.fixed _ _ 0)).div (Ready.fixed _ _ Rates.ε)
  (((Meter.fixed m x (10^12)).integerBelow r).coe.mul
    (Ready.fixed _ _ Rates.ε)).change fun i => bounded_trim (he i)
end Tempo.Joint
