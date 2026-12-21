import Word3.RankOrdinal

/-! Project one stored digit vector to k selected coordinates. Successive
short-word multiply-adds produce the same first-coordinate-most-significant
type as the finite histogram code. -/

namespace Word3.Rank.BinData
open Word3.Ram DotRam Raw Packed
variable {p d k c s w a t : ℕ} [hp : Fact p.Prime] {m : Store}

def Coordinates (m : Store) (t : ℕ) (z : Fin k → Fin d) :=
  ∀ i, m (t+i.val) = ↑(z i).val

def projectCode (t : ℕ) : ℕ → Code
  | 0 => .skip
  | k+1 =>
    Raw.next (.bin 59 .add 57 t) <|
    Raw.next (.load 59 59) <|
    Raw.next (.bin 58 .mul 58 53) <|
    Raw.next (.bin 58 .add 58 59) <|
    projectCode (t+1) k

theorem pack_tail (v : Dig p (k+1)) :
    pack v = (v 0).val*p^k + pack (Fin.tail v : Dig p k) := by
  let i : Fin p := ⟨(v 0).val,ZMod.val_lt _⟩
  have he : (i.val : ZMod p) = v 0 := ZMod.natCast_zmod_val _
  have h := pack_cons i (Fin.tail v)
  rw [he,Fin.cons_self_tail] at h
  exact h

theorem project_code (I : Store) (r : ℕ) (hs : s ≤ w)
    (z : Fin k → Fin d) (x : Dig p d) (ha : 60 ≤ a) (ha' : a+d ≤ s)
    (ht : 60 ≤ t) (ht' : t+k ≤ s)
    (h₀ : m 57 = a) (h₁ : m 53 = p) (hc : m 58 = c) (hw : (c+1)*p^k ≤ w)
    (hpos : Coordinates m t z) (hx : Block m a x) :
    ∃ out, Run I r s w (projectCode t k) m out (k*68+1) ∧
      out 58 = ↑(c*p^k+pack (x ∘ z)) ∧ ∀ j, j ≠ 58 → j ≠ 59 → out j = m j := by
  induction k generalizing t m c with
  | zero => exact ⟨m,.skip,by simp [pack,hc],fun _ _ _ => rfl⟩
  | succ k ih =>
    let y := (x (z 0)).val
    let addr := a+(z 0).val
    have hy : y < p := ZMod.val_lt _
    have hl : 60 ≤ addr := by unfold addr;omega
    have hu : addr < s := by unfold addr;omega
    have hcst : (c*p+y+1)*p^k ≤ w := by
      rw [pow_succ' p, ← mul_assoc] at hw
      exact (Nat.mul_le_mul_right _ (by rw [Nat.succ_mul];omega)).trans hw
    have hcap := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.out.pos)).trans hcst
    let m₁ := set m 59 addr
    let m₂ := set m₁ 59 y
    let m₃ := set m₂ 58 (↑(c*p) : ℤ)
    let m₄ := set m₃ 58 (↑(c*p+y) : ℤ)
    have h0 : m t = ↑(z 0).val := hpos 0
    have r₁ : Run I r s w (.atom (.bin 59 .add 57 t)) m m₁ 16 :=
      atom_value (i := .bin 59 .add 57 t) (z := ↑addr) (by simp [Instr.access];omega)
        (by rw [Instr.value,h₀,h0,Op.eval];exact (Int.natCast_add _ _).symm)
        (by rw [Int.natAbs_natCast];omega)
    have ptr : m₁ 59 = addr := set_same _ _ _
    have r₂ : Run I r s w (.atom (.load 59 59)) m₁ m₂ 16 :=
      atom_value (i := .load 59 59) (z := ↑y) (by simp [Instr.access,ptr];omega)
        (by rw [Instr.value,ptr,Int.toNat_natCast]; exact (set_ne _ _ (by omega)).trans (hx (z 0)))
        (by rw [Int.natAbs_natCast];omega)
    have r₃ : Run I r s w (.atom (.bin 58 .mul 58 53)) m₂ m₃ 16 :=
      atom_value (i := .bin 58 .mul 58 53) (z := ↑(c*p))
        (by simp [Instr.access];omega)
        (by simp [Instr.value,Op.eval,m₂,m₁,Ram.set,hc,h₁]) (by rw [Int.natAbs_natCast];omega)
    have r₄ : Run I r s w (.atom (.bin 58 .add 58 59)) m₃ m₄ 16 :=
      atom_value (i := .bin 58 .add 58 59) (z := ↑(c*p+y))
        (by simp [Instr.access];omega)
        (by simp [Instr.value,Op.eval,m₃,m₂,Ram.set]) (by rw [Int.natAbs_natCast];omega)
    have frame (j) (hj : j ≠ 58) (hj' : j ≠ 59) : m₄ j = m j := by
      simp [m₄,m₃,m₂,m₁,Ram.set,hj,hj']
    have coords : Coordinates m₄ (t+1) (Fin.tail z : Fin k → Fin d) := by
      intro i
      rw [show t+1+i.val = t+i.succ.val by simp;omega]
      exact (frame _ (by omega) (by omega)).trans (hpos i.succ)
    have hData : Block m₄ a x := fun i =>
      (frame _ (by omega) (by omega)).trans (hx i)
    obtain ⟨out,rr,he,hf⟩ :=
      ih (Fin.tail z) (show 60 ≤ t+1 by omega) (by omega)
        ((frame _ (by decide) (by decide)).trans h₀) ((frame _ (by decide) (by decide)).trans h₁)
        (set_same _ _ _) hcst coords hData
    have run := Run.seq r₁ (Run.seq r₂ (Run.seq r₃ (Run.seq r₄ rr)))
    refine ⟨out,?_,?_,fun i h₁ h₂ => (hf i h₁ h₂).trans (frame i h₁ h₂)⟩
    · rw [show k.succ*68+1 = 16+(16+(16+(16+(k*68+1)+1)+1)+1)+1 by omega]
      exact run
    rw [he, pack_tail (x ∘ z)]
    change (↑((c*p+y)*p^k+pack (x ∘ (Fin.tail z : Fin k → Fin d))) : ℤ) =
      ↑(c*p^(k+1)+(y*p^k+pack (x ∘ (Fin.tail z : Fin k → Fin d))))
    rw [pow_succ' p k,← mul_assoc,add_mul,add_assoc]

end Word3.Rank.BinData
