import Word3.RankCarryStart

/-!
One projection visit of the outer carry loop. The translated subprogram
reads the carry from register 5 and cannot overwrite the loop state.
Addresses at and beyond the end of the projection window are preserved.
-/

namespace Word3.Rank.AllCarries
open Word3.Ram Word3.Carry Raw DotRam BatchRam FieldRam
variable {p b d κ h n s w K i : ℕ} [hp : Fact p.Prime] {x : Instance} {m u : Store}

def visit (p b κ K : ℕ) [Fact p.Prime] : Code :=
  .seq (.atom (.copy 5 3)) (Relocate.code 5 (fullCode p b κ K))

def stopAt (p K d : ℕ) [Fact p.Prime] (x : Instance) :=
  5 + fullSpace p (d+1) K (Raw.total x)

structure Init (p b κ K n d s w : ℕ) [Fact p.Prime] (x : Instance) : Prop where
  base : 2 ≤ b
  prime : 4*b < p
  count : Count b (4*n^κ) d
  regs : 17 ≤ s
  space : stopAt p K d x ≤ s
  width : s ≤ w
  words : (n+2)^wordFactor p b κ K ≤ w
  carries : 2^d ≤ w

structure Seen (p b M K d : ℕ) [Fact p.Prime] (x : Instance) (i : ℕ) (m u : Store) : Prop where
  index : Header d i u
  rows : PositionRows p b M K x (patternOf d i) (Relocate.view 5 u)
  table : MatrixData (Relocate.view 5 u) (dest p K)
    (fun j : Fin (height p (d+1) K) => wordVector p (d+1) K (atRow p (d+1) K j.val))
  high : ∀ j, stopAt p K d x ≤ j → u j = m j

theorem visit_run (hx : Admissible x n κ h) (init : Init p b κ K n d s w x)
    (hi : i < 2^d) (hm : Header d i m) :
    ∃ u t, Run (x.tape n) (inputWords n) s w (visit p b κ K) m u t ∧
      t ≤ 4 * statedTime p b κ K n + 17 ∧ Seen p b (n^κ) K d x i m u := by
  let v := set m 5 i
  have hs := init.regs
  have hw := init.carries
  have copy : Run (x.tape n) (inputWords n) s w (.atom (.copy 5 3)) m v 16 :=
    atom_value (i := .copy 5 3) (z := ↑i) (by simp [Instr.access];omega) hm.mask
      (by rw [Int.natAbs_natCast];omega)
  have harg : Relocate.view 5 v 0 = ↑(bits (patternOf d i)) := by
    rw [bits_pattern hi]
    exact set_same _ _ _
  obtain ⟨y,t,run,ht,_,_,_,_,_,hrows,htable,hend⟩ :=
    project_with_count p K hx init.base init.prime init.count (patternOf d i) harg
  obtain ⟨out,t',rr,ht',he,hf⟩ := Relocate.simulate (q := 5) (by decide) init.space
    init.width init.words run (u := v) rfl
  refine ⟨_,_,.seq copy rr,by omega,?_,?_,?_,?_⟩
  · exact ⟨(hf 2 (by decide) (by decide)).trans ((set_ne _ _ (by decide)).trans hm.left),
      (hf 3 (by decide) (by decide)).trans ((set_ne _ _ (by decide)).trans hm.mask),
      (hf 4 (by decide) (by decide)).trans ((set_ne _ _ (by decide)).trans hm.one)⟩
  · rw [he];exact hrows
  · rw [he];exact htable
  intro j hj
  unfold stopAt at hj
  have hj₀ : 5 < j := by
    have hs' : 17 ≤ fullSpace p (d+1) K (Raw.total x) :=
      (Nat.le_add_right 17 (address p K).span).trans ((Nat.le_succ _).trans (le_max_left _ _))
    omega
  have high := hend (j-5) (by omega)
  have hv := (Relocate.read_view he (j-5)).trans high
  rw [Relocate.view,show 5+(j-5) = j by omega] at hv
  exact hv.trans (set_ne _ _ hj₀.ne')

def bump : Code := Raw.next (.bin 3 .add 3 4) (.atom (.bin 2 .sub 2 4))

def updated (d i : ℕ) (m : Store) := set (set m 3 (↑(i+1) : ℤ)) 2 (↑(2^d-(i+1)) : ℤ)

theorem bump_run (I : Store) (r : ℕ) (hs : 5 ≤ s) (hw : 2^d ≤ w)
    (hi : i < 2^d) (hm : Header d i m) :
    Run I r s w bump m (updated d i m) 33 ∧ Header d (i+1) (updated d i m) := by
  let v := set m 3 (↑(i+1) : ℤ)
  have r₁ : Run I r s w (.atom (.bin 3 .add 3 4)) m v 16 :=
    atom_value (i := .bin 3 .add 3 4) (z := ↑(i+1)) (by simp [Instr.access];omega)
      (by rw [Instr.value,Op.eval,hm.mask,hm.one];omega) (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 2 .sub 2 4)) v (updated d i m) 16 :=
    atom_value (i := .bin 2 .sub 2 4) (z := ↑(2^d-(i+1))) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,v,Ram.set,hm.left,hm.one];omega)
      (by rw [Int.natAbs_natCast];omega)
  exact ⟨.seq r₁ r₂,set_same _ _ _,(set_ne _ _ (by decide)).trans (set_same _ _ _),
    (set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans hm.one)⟩

end Word3.Rank.AllCarries
