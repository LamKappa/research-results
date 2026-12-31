import BOne.MainLarge

/-! End of the caller proof. The conclusions in this module are
conditional on two local instruction implementations. They do not turn
the unproved rectangular estimate into a declaration of that estimate.
The declaration names printed by the audit are part of the interface. -/
set_option autoImplicit false
set_option exponentiation.threshold 2200000
set_option maxHeartbeats 600000
noncomputable section
namespace BOne.Caller
open Word3
variable {p m k κ w : ℕ} [Fact p.Prime]

structure Devices (T : Setup.Rig κ p m k) (w : ℕ) where
  trials : Main.TrialSource T w
  terminal : Main.Terminal T w (Main.U κ p w)

def Provides (κ w : ℕ) :=
  ∃ p : ℕ, ∃ _hp : Fact p.Prime, ∃ m k : ℕ, ∃ T : Setup.Rig κ p m k, Nonempty (Devices T w)

theorem client {T : Setup.Rig κ p m k} (D : Devices T w) :
    ∃ (c : Ram.Code) (d C : ℕ) (A B : ℝ), 0 < d ∧ 0 < C ∧ 0 < A ∧ 0 < B ∧
      ∀ n (x : Instance), Admissible x n κ w →
        ∃ y s t, Completion c n d x y s t ∧ x.Rows y ∧
          limit n d ≤ 2^(((n+2).log2+1)*d) ∧
          total n s t^10000 ≤ C*(n+2)^18158 ∧ s^100000 ≤ C*(n+2)^162883 ∧
          total n s t^1000000 ≤ C*(n+2)^1815797 ∧ s^1000000 ≤ C*(n+2)^1628824 ∧
          (0 < n → (total n s t : ℝ) ≤ A*(n:ℝ)^((18158:ℝ)/10000) ∧
                    (s:ℝ) ≤ B*(n:ℝ)^((162883:ℝ)/100000)) := by
  obtain ⟨c,d,C,hd,hC,h⟩ := Main.linked T w D.trials D.terminal
  refine ⟨c,d,C,factor C 18158 10000,factor C 162883 100000,hd,hC,
    factor_pos ..,factor_pos ..,?_⟩
  intro n x hx
  obtain ⟨y,s,t,act,rows,clock,area,hg,hr⟩ := h n x hx
  refine ⟨y,s,t,act,rows,word_width n d,clock,area,hg,hr,?_⟩
  intro hn
  have ht := power_read clock (by decide) hn
  have hs := power_read area (by decide) hn
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at ht hs
  exact ⟨ht,hs⟩

theorem reduce (supply : ∀ k w, 0 < k → Provides k w) : ThreeList := by
  intro κ w hk
  obtain ⟨p,hp,m,k,T,⟨D⟩⟩ := supply κ w hk
  obtain ⟨c,d,C,a,b,h⟩ := Main.linked T w D.trials D.terminal
  exact ⟨c,d,C,a,b,h.meets⟩

end BOne.Caller
