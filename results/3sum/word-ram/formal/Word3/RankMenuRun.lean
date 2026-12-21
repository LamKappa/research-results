import Word3.RankMenuLayout

/-!
One fixed program searches for the extension modulus and writes the entire
row menu to a contiguous array. The program, offset and exponent depend only
on p and K. Only d is supplied in memory. Scale is bounded linearly in d+1
by scale_linear, so these are polynomial bounds in the digit dimension.
-/

namespace Word3.Rank
open Word3.Ram

namespace Scalar
theorem dest_ge {A : Type} {C : Context A} {N : A → ℕ} (n : Calc C N) (F : A → ℕ → ℕ)
    (a : ℕ) (ha : C.lo ≤ a)
    (f : Calc (iterCtx C N (fun _ _ => 0) a ha) (fun y => F y.1 y.2.val)) :
    a ≤ (writeArray n F a ha f).dest := by
  unfold writeArray
  dsimp only
  omega
end Scalar

namespace FieldRam
open Scalar Packed DotRam
variable {p K d r s w : ℕ} [hp : Fact p.Prime] {m : Store}

def program (p K : ℕ) [Fact p.Prime] : Code :=
  .seq (builder p K).code (writer p K).code

def dest (p K : ℕ) [Fact p.Prime] := (writer p K).dest

theorem dest_bound (p K : ℕ) [Fact p.Prime] : 17 + (builder p K).span ≤ dest p K := by
  unfold dest writer
  exact dest_ge _ _ _ _ _

def space (p d K : ℕ) [Fact p.Prime] := dest p K + length p d K

def exponent (p K : ℕ) [Fact p.Prime] :=
  max (max (builder p K).exp (writer p K).exp)
    (max 3 (Nat.clog 2 (dest p K + (program p K).size))) + 8

def cap (p d K : ℕ) [Fact p.Prime] := (scale p K d)^(exponent p K)

theorem cap_bounds (p d K : ℕ) [Fact p.Prime] :
    space p d K ≤ cap p d K ∧ (program p K).size ≤ cap p d K ∧
      (scale p K d)^(builder p K).exp + (scale p K d)^(writer p K).exp + 1 ≤ cap p d K := by
  let M := max (max (builder p K).exp (writer p K).exp)
    (max 3 (Nat.clog 2 (dest p K + (program p K).size)))
  have h₂ := scale_two (p := p) K d
  have hB := power_mono h₂ (show (builder p K).exp ≤ M by unfold M;omega)
  have hW := power_mono h₂ (show (writer p K).exp ≤ M by unfold M;omega)
  have hL := (length_bound (p := p) K d).trans (power_mono h₂ (show 3 ≤ M by unfold M;omega))
  have hD : dest p K + (program p K).size ≤ (scale p K d)^M :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans ((Nat.pow_le_pow_left h₂ _).trans
      (power_mono h₂ (by unfold M; omega)))
  have h : (scale p K d)^M + (scale p K d)^M + 128 ≤ cap p d K := overhead h₂ M
  unfold space
  omega

theorem run (p K d : ℕ) [Fact p.Prime] (I : Store) (r : ℕ)
    (hs : space p d K ≤ s) (hw : s ≤ w) (hcap : cap p d K ≤ w) (hm : m 0 = d) :
    ∃ out ticks, Run I r s w (program p K) m out ticks ∧ ticks ≤ cap p d K ∧
      out 0 = d ∧ out 1 = ↑(search p (extensionDegree p d K)) ∧
      out (start p K + 3) = ↑(space p d K) ∧
      BatchRam.MatrixData out (dest p K)
        (fun j : Fin (height p d K) => wordVector p d K (atRow p d K j.val)) ∧
      ∀ j, space p d K ≤ j → out j = m j := by
  have hstart := dest_bound p K
  have hc := (cap_bounds p d K).2.2
  have hD : dest p K ≤ s := (Nat.le_add_right _ (length p d K)).trans hs
  obtain ⟨u,t₁,r₁,h₁,hpre,hval⟩ :=
    (builder p K).run d m I r (dest p K) w hm (by omega) (by change (scale p K d)^(builder p K).exp ≤ w;omega)
  have hready : (prepared p K).ready d u := ⟨(hpre 0 (by decide)).trans hm,hval⟩
  obtain ⟨v,t₂,r₂,h₂,hpr,hptr,hread,hend⟩ :=
    (writer p K).run d u I r s w hready hs hw (by change (scale p K d)^(writer p K).exp ≤ w;omega)
  change t₁ ≤ (scale p K d)^(builder p K).exp at h₁
  change t₂ ≤ (scale p K d)^(writer p K).exp at h₂
  refine ⟨_,_,.seq (more_memory r₁ hD) r₂,by omega,?_,?_,hptr,?_,?_⟩
  · exact (hpr 0 (by unfold start;omega)).trans hready.1
  · exact (hpr 1 (by unfold start;omega)).trans hready.2
  · intro j i
    have hl : j.val*d+i.val < length p d K := by
      have ht := Nat.mul_le_mul_right d j.isLt
      rw [Nat.succ_mul] at ht
      unfold length
      omega
    rw [Nat.add_assoc]
    exact (hread _ hl).trans (congrArg Int.ofNat (row_entry p d K j.val i))
  · intro j hj
    have h : dest p K ≤ j := (Nat.le_add_right _ _).trans hj
    exact (hend j hj).trans (r₁.outside h)

theorem allocated (p K d : ℕ) [Fact p.Prime] (I : Store) (r : ℕ) (hm : m 0 = d) :
    ∃ out ticks, Run I r (space p d K) (cap p d K) (program p K) m out ticks ∧
      ticks ≤ cap p d K ∧ out 0 = d ∧ out 1 = ↑(search p (extensionDegree p d K)) ∧
      out (start p K + 3) = ↑(space p d K) ∧
      BatchRam.MatrixData out (dest p K)
        (fun j : Fin (height p d K) => wordVector p d K (atRow p d K j.val)) ∧
      ∀ j, space p d K ≤ j → out j = m j :=
  run p K d I r le_rfl (cap_bounds p d K).1 le_rfl hm

theorem poly_bound (p K d : ℕ) [Fact p.Prime] :
    cap p d K ≤ (2*p+p^(2*K+1))^(exponent p K) * (d+1)^(exponent p K) := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (scale_linear p K d) _

end FieldRam
end Word3.Rank
