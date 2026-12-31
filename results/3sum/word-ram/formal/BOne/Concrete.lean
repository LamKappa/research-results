import BOne.SingleProgram
import BOne.SingleRows

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 16384
namespace BOne.Verified
open Word3

/-! Direct readings of the two contracts with simultaneous real
power bounds. Both start at the all-zero writable store. The
instruction tree cannot read its time or space allowance. -/
set_option exponentiation.threshold 2100000

def OnThree :=
  ∀ κ w : ℕ, 0 < κ → ∃ (c : Ram.Code) (d C : ℕ) (A B : ℝ),
    0 < d ∧ 0 < C ∧ 0 < A ∧ 0 < B ∧
    ∀ n (x : Instance), Admissible x n κ w →
      ∃ y s t,
        c.size ≤ limit n d ∧ s ≤ limit n d ∧ inputWords n ≤ limit n d ∧
        limit n d ≤ 2^(((n+2).log2+1)*d) ∧
        Ram.Fits (limit n d) (x.tape n) ∧
        Ram.Run (x.tape n) (inputWords n) s (limit n d) c zero y t ∧
        Ram.Fits (limit n d) y ∧ (∀ i, s ≤ i → y i=0) ∧
        4*x.c ≤ s ∧ x.Rows y ∧
        total n s t^10000 ≤ C*(n+2)^18158 ∧ s^100000 ≤ C*(n+2)^162883 ∧
        (0 < n → (total n s t : ℝ) ≤ A*(n:ℝ)^((18158:ℝ)/10000) ∧
                  (s:ℝ) ≤ B*(n:ℝ)^((162883:ℝ)/100000))

def OnSingle :=
  ∀ κ w : ℕ, 0 < κ → ∃ (c : Ram.Code) (d C : ℕ) (A B : ℝ),
    0 < d ∧ 0 < C ∧ 0 < A ∧ 0 < B ∧
    ∀ n (x : Single), x.len ≤ n → (∀ i, (x.val i).natAbs ≤ n^κ) →
      (∀ i, (x.f i).natAbs ≤ (n+2)^w) → (∀ i, (x.g i).natAbs ≤ (n+2)^w) →
      ∃ y s t,
        c.size ≤ limit n d ∧ s ≤ limit n d ∧ 2+3*n ≤ limit n d ∧
        limit n d ≤ 2^(((n+2).log2+1)*d) ∧
        Ram.Fits (limit n d) (Single.compact n x) ∧
        Ram.Run (Single.compact n x) (2+3*n) s (limit n d) c zero y t ∧
        Ram.Fits (limit n d) y ∧ (∀ i, s ≤ i → y i=0) ∧
        4*x.len ≤ s ∧ x.rows y ∧ x.symmetries y ∧
        total n s t^10000 ≤ C*(n+2)^18158 ∧ s^100000 ≤ C*(n+2)^162883 ∧
        (0 < n → (total n s t : ℝ) ≤ A*(n:ℝ)^((18158:ℝ)/10000) ∧
                  (s:ℝ) ≤ B*(n:ℝ)^((162883:ℝ)/100000))

theorem init (w : ℕ) : Ram.Fits w zero := fun _ => Nat.zero_le _

theorem on_three (h : ThreeList) : OnThree := by
  intro κ w hk
  obtain ⟨c,d,C,hd,hC,H⟩ := h κ w hk
  refine ⟨c,d,C,factor C 18158 10000,factor C 162883 100000,
    hd,hC,factor_pos ..,factor_pos ..,?_⟩
  intro n x hx
  obtain ⟨y,s,t,r,ht,hs⟩ := H n x hx
  refine ⟨y,s,t,r.program,r.workspace,r.inrange,word_width n d,r.short,r.executed,
    r.executed.safe (init _),fun _ h => r.executed.outside h,r.allocated,
    r.correct.rows,ht,hs,?_⟩
  intro hn
  have h1 := power_read ht (by omega) hn
  have h2 := power_read hs (by omega) hn
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at h1 h2
  exact ⟨h1,h2⟩

theorem on_single (h : NativeSingle) : OnSingle := by
  intro κ w hk
  obtain ⟨c,d,C,hd,hC,H⟩ := h κ w hk
  refine ⟨c,d,C,factor C 18158 10000,factor C 162883 100000,
    hd,hC,factor_pos ..,factor_pos ..,?_⟩
  intro n x hx hv hf hg
  have h0 : Admissible x.input n κ w :=
    ⟨hx,hx,hx,hv,hv,fun k => by simpa [Single.input] using hv k,hf,hg⟩
  obtain ⟨y,s,t,hc,hw,hi,hb,r,ho,ha,ht,hs⟩ := H n x h0
  refine ⟨y,s,t,hc,hw,hi,word_width n d,hb,r,
    r.safe (init _),fun _ h => r.outside h,ho,x.read_rows y ha,x.read_symmetries y ha,
    ht,hs,?_⟩
  intro hn
  have h1 := power_read ht (by omega) hn
  have h2 := power_read hs (by omega) hn
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at h1 h2
  exact ⟨h1,h2⟩

end BOne.Verified
