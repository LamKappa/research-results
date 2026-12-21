import Word3.RankBlock

/-! Read the four original lengths and recover the dynamic dimensions
and data pointers from the completed projection computation. -/

namespace Word3.Rank.Deploy
open Word3.Ram DotRam
variable {p k i j s w r b n : ℕ} {J : Job p k} {m : Store}

def lengths (k : ℕ) : List Instr :=
  [.const 1 0,.input (header k+15) 1,.const 1 1,.input (header k+16) 1,
   .const 1 2,.input (header k+17) 1,.const 1 3,.input (header k+18) 1]

structure Lengths (J : Job p k) (m : Store) : Prop where
  n : m (header k+15) = J.n
  a : m (header k+16) = J.x.a
  b : m (header k+17) = J.x.b
  c : m (header k+18) = J.x.c

theorem length_run (h : J.Valid) (hs : header k+18 < s) (hw : s ≤ w)
    (hn : J.n ≤ w) (m : Store) :
    ∃ u, Run (J.x.tape J.n) (inputWords J.n) s w (block (lengths k)) m u 137 ∧
      Lengths J u ∧ u 0 = m 0 ∧
      ∀ j, 9 ≤ j → (j < header k+15 ∨ header k+18 < j) → u j = m j := by
  let vals : List ℤ := [0,J.n,1,J.x.a,2,J.x.b,3,J.x.c]
  have ha := h.admissible.lengthA
  have hb := h.admissible.lengthB
  have hc := h.admissible.lengthC
  have h0 : 64 ≤ header k := Nat.le_add_right _ _
  have ready : Ready (J.x.tape J.n) (inputWords J.n) s w m (lengths k) vals := by
    simp [Ready,Instr.dest,Instr.access,Instr.value,Ram.set,lengths,vals,Instance.tape,inputWords]
    omega
  refine ⟨_,block_run ready,?_,after_fixed (by simp [lengths,Fixed]) _ _,?_⟩
  · constructor <;> simp [after,Instr.dest,lengths,vals,Ram.set]
  intro j hj hfar
  exact after_fixed (by simp [lengths,Fixed];omega) _ _

def readMeta (i j : ℕ) : Code :=
  Raw.next (.const 1 i) <| Raw.next (.bin 1 .add 0 1) (.atom (.load j 1))

theorem read_meta (I : Store) (r : ℕ) (hs : s ≤ w) (hj : 2 ≤ j) (hj' : j < s)
    (hb : 9 ≤ b) (hi : b+i < s) (h0 : m 0 = b) (hv : m (b+i) = ↑n) (hn : n ≤ w) :
    ∃ u, Run I r s w (readMeta i j) m u 50 ∧ u j = ↑n ∧
      ∀ l, l ≠ 1 → l ≠ j → u l = m l := by
  let u := set m 1 i
  let v := set u 1 (↑(b+i) : ℤ)
  let z := set v j n
  have r₁ : Run I r s w (.atom (.const 1 i)) m u 16 :=
    atom_value (i := .const 1 i) (z := ↑i) (by simp [Instr.access];omega) rfl
      (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 1 .add 0 1)) u v 16 :=
    atom_value (i := .bin 1 .add 0 1) (z := ↑(b+i)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u,Ram.set,h0]) (by rw [Int.natAbs_natCast];omega)
  have ptr : v 1 = ↑(b+i) := set_same _ _ _
  have r₃ : Run I r s w (.atom (.load j 1)) v z 16 :=
    atom_value (i := .load j 1) (z := ↑n) (by simp [Instr.access,ptr];omega)
      (by rw [Instr.value,ptr,Int.toNat_natCast]
          exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans hv))
      (by rw [Int.natAbs_natCast];omega)
  exact ⟨_,.seq r₁ (.seq r₂ r₃),set_same _ _ _,fun l h₁ h₂ =>
    (set_ne _ _ h₂).trans ((set_ne _ _ h₁).trans (set_ne _ _ h₁))⟩

end Word3.Rank.Deploy
