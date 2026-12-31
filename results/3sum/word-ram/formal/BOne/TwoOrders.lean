import BOne.Concrete
import BOne.RightScore

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 16384
namespace BOne.Verified
open Word3

/-! B1 §8. An input layout with B as the first source recovers the
right-key test on the original names. Only the two witness ports
are interchanged on readout. The physical order of the targets and
the weight attached to each source element stay unchanged. -/
open Roles

def Read (code : Ram.Code) (n d C : ℕ) (A B : ℝ) (x : Instance) (y : Ram.Store) :=
  ∃ s t, code.size ≤ limit n d ∧ s ≤ limit n d ∧ inputWords n ≤ limit n d ∧
    limit n d ≤ 2^(((n+2).log2+1)*d) ∧ Ram.Fits (limit n d) (x.tape n) ∧
    Ram.Run (x.tape n) (inputWords n) s (limit n d) code zero y t ∧
    Ram.Fits (limit n d) y ∧ (∀ i, s ≤ i → y i=0) ∧ 4*x.c ≤ s ∧ x.Rows y ∧
    total n s t^10000 ≤ C*(n+2)^18158 ∧ s^100000 ≤ C*(n+2)^162883 ∧
    (0 < n → (total n s t : ℝ) ≤ A*(n:ℝ)^((18158:ℝ)/10000) ∧
              (s:ℝ) ≤ B*(n:ℝ)^((162883:ℝ)/100000))

def SourceLayouts :=
  ∀ κ w : ℕ, 0 < κ → ∃ (code : Ram.Code) (d C : ℕ) (A B : ℝ),
    0 < d ∧ 0 < C ∧ 0 < A ∧ 0 < B ∧
    ∀ n (x : Instance), Admissible x n κ w →
      ∃ y z, Read code n d C A B x y ∧ Read code n d C A B (turn x) z ∧
        x.Rows (reorder z) ∧ ∀ k : Fin x.c,
           y (4*k.val) = z (4*k.val) ∧ y (4*k.val+1) = z (4*k.val+1) ∧
           (y (4*k.val)≠0 → ∃ i j, x.A i + x.B j=x.C k ∧
              z (4*k.val+3)=(i.val:ℤ)+1 ∧ z (4*k.val+2)=(j.val:ℤ)+1)

theorem source_layouts (h : OnThree) : SourceLayouts := by
  intro κ w hk
  obtain ⟨c,d,C,A,B,hd,hC,hA,hB,r⟩ := h κ w hk
  refine ⟨c,d,C,A,B,hd,hC,hA,hB,?_⟩
  intro n x hx
  obtain ⟨y,s,t,h₁⟩ := r n x hx
  obtain ⟨z,s',t',h₂⟩ := r n (turn x) (admissible hx)
  have hy : x.Rows y := h₁.2.2.2.2.2.2.2.2.2.1
  have hz : x.Rows (reorder z) := output x h₂.2.2.2.2.2.2.2.2.2.1
  refine ⟨y,z,⟨s,t,h₁⟩,⟨s',t',h₂⟩,hz,?_⟩
  intro k
  have hw := words z k.val
  have e := hz k
  rw [hw.1,hw.2.1,hw.2.2.1,hw.2.2.2] at e
  have eq := (hy k).1.trans e.1.symm
  exact ⟨eq,(hy k).2.1.trans e.2.1.symm,fun hn => e.2.2.2.2 (eq ▸ hn)⟩

end BOne.Verified
