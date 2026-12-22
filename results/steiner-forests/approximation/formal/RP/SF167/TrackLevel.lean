import RP.SF167.TrackSwap
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [QCode V] [QCode E] [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

open R67.Split ForestDP Band.Desk
namespace Track
variable {b' : V → ℚ} {t Y : ℚ} {N : Finset E}


def play (p : V → ℚ) (Y : ℚ) (scan : g.Scanner N) : ℕ → Finset E → Finset E
  | 0,F => F
  | n+1,F =>
    let d := price g F p
    match scan.run (less (allowance V Y) d) with
    | none => F
    | some (C,S) => play p Y scan n (changeBy g F p C S)

theorem play_ok (hy : 0 ≤ Y) (hm : g.Marked M p) (scan : g.Scanner N)
    (hs : F ⊆ N) (hf : g.Stable F p) (n : ℕ)
    (hcap : g.score F p ≤ n*allowance V Y) :
    let T := play g p Y scan n F
    ∃ m ≤ n, g.Descent N M p Y scan F T (price g T p) m := by
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    have hmarks : g.Marked (F ∩ M) p := fun i hi => hm _ (mem_inter.mp hi).2
    have hd := price_ok g hf inter_subset_left hmarks
    have hh := scan.valid _ (less_nn (allowance V Y) (price g F p))
    cases he : scan.run (less (allowance V Y) (price g F p)) with
    | none =>
      have hz : play g p Y scan n F = F := by cases n <;> simp [play,he]
      rw [hz];exact ⟨0,Nat.zero_le _,.endAt hs hf hd he⟩
    | some a =>
      obtain ⟨C,S⟩ := a
      rw [he] at hh
      obtain ⟨hr,hH,h1,h2,h3⟩ :=
        change_ok g hf hs hd (allowance_nn V hy) (C:=C) (S:=S) hh
      cases n with
      | zero =>
        rw [Nat.cast_zero,zero_mul] at hcap
        linarith only [hcap,h3,g.score_nn (changeBy g F p C S) p,allowance_nn V hy]
      | succ n =>
        rw [Nat.cast_add,Nat.cast_one] at hcap
        obtain ⟨m,h4,h5⟩ := ih n (Nat.lt_succ_self _) h1 h2 (by linarith only [hcap,h3])
        rw [play]
        simp only [he]
        exact ⟨m+1,Nat.succ_le_succ h4,.bought hs hf hd he hr hH h3 h5⟩

def level (p : V → ℚ) (Y : ℚ) (scan : g.Scanner N) (F : Finset E) :=
  play g p Y scan (rounds V) (beginAt g F p)

theorem level_ok (hy : 0 ≤ Y) (hn : ∀ v, 0 ≤ p v) (hpay : (∑ v, p v) = 2*Y)
    (hm : g.Marked M p) (scan : g.Scanner N) (hs : F ⊆ N) (hcap : g.score F p ≤ 2*Y) :
    let T := level g p Y scan F
    let d := price g T p
    g.Cleared N M T p d Y ∧ g.score T p ≤ g.score F p ∧
      ∃ H ⊆ F, g.Stable H p ∧ g.score H p ≤ g.score F p ∧
        ∃ m ≤ rounds V, g.Descent N M p Y scan H T d m := by
  obtain ⟨hH,hf,he⟩ := start_ok g hn F
  obtain ⟨m,hm',ht⟩ := play_ok g hy hm scan (hH.trans hs) hf (rounds V)
    ((he.trans hcap).trans_eq (rounds_suffice p hpay).symm)
  obtain ⟨hc,h'⟩ := g.end_level ht hy hpay
  exact ⟨hc,h'.trans he,_,hH,hf,he,m,hm',ht⟩
end Track
end
end R67.Net
