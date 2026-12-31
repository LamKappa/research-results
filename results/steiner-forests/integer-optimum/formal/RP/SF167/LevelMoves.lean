import RP.SF167.PrizeCut
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {b' : V → ℚ} {t Y : ℚ} {N : Finset E}


theorem score_nn (F : Finset E) (p : V → ℚ) : 0 ≤ g.score F p :=
  add_nonneg (g.bill_nn _) (sum_nonneg (fun _ _ => peak_nn _ _))

/-- One improving exchange is charged only on the physical union actually
retained. Choosing a stable subforest of that union suffices. -/
theorem improve_level (hf : g.Stable F p) (hs : F ⊆ N) (hd : g.Prices F M p d)
    (ht : 0 ≤ t) (ha : g.Gain N (less t d) C S) :
    ∃ R ⊆ F, ∃ H ⊆ (F \ R) ∪ C, H ⊆ N ∧ g.Stable H p ∧ g.score H p + t < g.score F p := by
  obtain ⟨R,hr,hw⟩ := g.withdraw hf hd S
  obtain ⟨H,hh,hH,hcap⟩ := g.stabilize hf.nn (F \ R ∪ C)
  refine ⟨R,hr,H,hh,hh.trans (union_subset (sdiff_subset.trans hs) ha.1),hH,?_⟩
  linarith only [hcap _ (Subset.refl _),hw _ ha.2.1,g.gain_net ht ha,
    g.bill_nn ((F \ R) ∩ C)]

def rounds (V : Type) [Fintype V] := 200000000 * Fintype.card V

omit [DecidableEq V] in
theorem rounds_suffice (p : V → ℚ) (hpay : (∑ v, p v) = 2*Y) :
    (rounds V:ℚ)*allowance V Y = 2*Y := by
  by_cases h : Fintype.card V = 0
  · have h' : IsEmpty V := Fintype.card_eq_zero_iff.mp h
    rw [← hpay]
    simp [rounds]
  · unfold rounds allowance Δ
    push_cast
    field_simp
    ring

/-- All successful replies, including their material, deletion and terminal
scanner response. The type records exactly how many successful moves occurred. -/
inductive Descent (N M : Finset E) (p : V → ℚ) (Y : ℚ) (scan : g.Scanner N) :
    Finset E → Finset E → (V → ℚ) → ℕ → Prop
  | endAt {F : Finset E} {d : V → ℚ}
      (sub : F ⊆ N) (stable : g.Stable F p) (quote : g.Prices F (F ∩ M) p d)
      (decline : scan.run (less (allowance V Y) d) = none) :
      Descent N M p Y scan F F d 0
  | bought {F H T C R : Finset E} {S : Finset V} {d d' : V → ℚ} {n : ℕ}
      (sub : F ⊆ N) (stable : g.Stable F p) (quote : g.Prices F (F ∩ M) p d)
      (buy : scan.run (less (allowance V Y) d) = some (C,S))
      (drop : R ⊆ F) (raw : H ⊆ (F \ R) ∪ C)
      (decreases : g.score H p + allowance V Y < g.score F p)
      (tail : Descent N M p Y scan H T d' n) :
      Descent N M p Y scan F T d' (n+1)

variable {scan : g.Scanner N}

theorem descend (hy : 0 ≤ Y) (hm : g.Marked M p) (scan : g.Scanner N)
    (hs : F ⊆ N) (hf : g.Stable F p) (n : ℕ)
    (hcap : g.score F p ≤ n*allowance V Y) :
    ∃ T d m, g.Descent N M p Y scan F T d m ∧ m ≤ n := by
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    have hmarks : g.Marked (F ∩ M) p := fun i hi => hm _ (mem_inter.mp hi).2
    obtain ⟨d,hd⟩ := g.forest_prices hf inter_subset_left hmarks
    have hh := scan.valid _ (less_nn (allowance V Y) d)
    cases he : scan.run (less (allowance V Y) d) with
    | none => exact ⟨F,d,0,.endAt hs hf hd he,Nat.zero_le _⟩
    | some a =>
      obtain ⟨C,S⟩ := a
      rw [he] at hh
      obtain ⟨R,hr,H,hH,h1,h2,h3⟩ :=
        g.improve_level hf hs hd (allowance_nn V hy) (C:=C) (S:=S) hh
      cases n with
      | zero =>
        rw [Nat.cast_zero,zero_mul] at hcap
        linarith only [hcap,h3,g.score_nn H p,allowance_nn V hy]
      | succ n =>
        rw [Nat.cast_add,Nat.cast_one] at hcap
        obtain ⟨T,d',m,h4,h5⟩ := ih n (Nat.lt_succ_self _) h1 h2 (by linarith only [hcap,h3])
        exact ⟨T,d',m+1,.bought hs hf hd he hr hH h3 h4,Nat.succ_le_succ h5⟩

end
end R67.Net
