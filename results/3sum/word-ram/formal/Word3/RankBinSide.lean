import Word3.RankBinProgram

/-!
For B the newly compressed IDs of a side are needed even after A has
finished. The A refinement is rerun explicitly and charged. The resulting
identifier vector is placed before the type buffer and is unchanged by the
B reduction. All three sides share the same temporary span.
-/

namespace Word3.Rank.BinData
open Word3.Ram DotRam Partition Finset
variable {A : Type} {p d k t n j s w base : ℕ} {m u v : Store}
variable {S : Shared} {R : Side A}

def fresh (S : Shared) (R : Side A) (p : ℕ) (labels : A → ℕ) : Side A where
  loc := ⟨resultAt S R p,R.loc.positions,R.loc.len⟩
  items := R.items
  key := labels
  pos := R.pos
  length := R.length
  unique := R.unique

def layout (S : Shared) (R : Side A) (p base : ℕ) (x : A → Dig p d) (labels : A → ℕ) :
    Layout A p d :=
  ⟨fresh S R p labels,base,top S R p,x⟩

def finishAt (S : Shared) (R : Side A) (p k : ℕ) :=
  endAt (top S R p + R.loc.len) (p^k) R.loc.len

theorem finish_size (S : Shared) (R : Side A) (p k : ℕ) :
    finishAt S R p k = S.tmp + (2*p+2*p^k+4)*R.loc.len := by
  rw [finishAt,footprint]
  unfold endAt outBase
  ring

def configure (p t : ℕ) : Code :=
  Raw.next (.copy 36 (t+2)) <|
  Raw.next (.copy 50 (t+1)) <|
  Raw.next (.const 48 1) <|
  Raw.next (.const 53 p) <|
  Raw.next (.bin 51 .mul 36 53) <|
  Raw.next (.bin 51 .add 51 51) <|
  Raw.next (.bin 51 .add 51 36) <|
  Raw.next (.bin 51 .add 51 24) <|
  Raw.next (.bin 52 .add 51 36) <|
  .atom (.bin 35 .add 52 36)

def side (p k t : ℕ) [Fact p.Prime] : Code :=
  Raw.next (.const 0 0) (.seq (sideCode p t) (.seq (configure p t) (runCode p k)))

def sideTime (p k d n : ℕ) := sideTicks p n + totalTicks p k d n + 188

def ProtectedSide (S : Shared) (k upper : ℕ) (m u : Store) :=
  ∀ i, (5 ≤ i ∧ i < 14) ∨ (22 ≤ i ∧ i < 35) ∨ i = 45 ∨ i = 49 ∨
    (60+k ≤ i ∧ (i < S.tmp ∨ upper ≤ i)) → u i = m i

structure Config (m : Store) (S : Shared) (R : Side A) (p : ℕ) : Prop where
  table : m 35 = ↑(top S R p+R.loc.len)
  count : m 36 = R.loc.len
  one : m 48 = 1
  positions : m 50 = R.loc.positions
  ids : m 51 = resultAt S R p
  types : m 52 = top S R p
  prime : m 53 = p

theorem configure_run (I : Store) (r : ℕ) (hs : s ≤ w) (hp : p ≤ w) (h34 : t+2 < 35)
    (fit : Shape S R.loc p t s) (h60 : 60 ≤ S.tmp) (hsize : top S R p + R.loc.len ≤ s)
    (place : Placed m S R.loc t) :
    ∃ out, Run I r s w (configure p t) m out 169 ∧ Config out S R p ∧
      ∀ i, i < 35 ∨ i=41 ∨ i=45 ∨ i=49 ∨ 60 ≤ i → out i = m i := by
  have ht := fit.header
  have hpos := fit.posEnd
  have hright : top S R p = resultAt S R p + R.loc.len := rfl
  have hval : resultAt S R p = S.tmp+R.loc.len+2*(R.loc.len*p) := rfl
  let a := set m 36 R.loc.len
  let b := set a 50 R.loc.positions
  let c := set b 48 1
  let e := set c 53 p
  let f := set e 51 (↑(R.loc.len*p) : ℤ)
  let g := set f 51 (↑(2*(R.loc.len*p)) : ℤ)
  let y := set g 51 (↑(2*(R.loc.len*p)+R.loc.len) : ℤ)
  let z := set y 51 (resultAt S R p)
  let i := set z 52 (top S R p)
  let o := set i 35 (↑(top S R p+R.loc.len) : ℤ)
  have r₁ : Run I r s w (.atom (.copy 36 (t+2))) m a 16 :=
    atom_value (i := .copy 36 (t+2)) (z := ↑R.loc.len) (by simp [Instr.access];omega)
      place.len (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.copy 50 (t+1))) a b 16 :=
    atom_value (i := .copy 50 (t+1)) (z := ↑R.loc.positions) (by simp [Instr.access];omega)
      ((set_ne _ _ (by omega)).trans place.positions) (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.const 48 1)) b c 16 :=
    atom_value (i := .const 48 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  have r₄ : Run I r s w (.atom (.const 53 p)) c e 16 :=
    atom_value (i := .const 53 p) (z := ↑p) (by simp [Instr.access];omega) rfl
      (by rw [Int.natAbs_natCast];omega)
  have r₅ : Run I r s w (.atom (.bin 51 .mul 36 53)) e f 16 :=
    atom_value (i := .bin 51 .mul 36 53) (z := ↑(R.loc.len*p)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,e,c,b,a,Ram.set]) (by rw [Int.natAbs_natCast];omega)
  have r₆ : Run I r s w (.atom (.bin 51 .add 51 51)) f g 16 :=
    atom_value (i := .bin 51 .add 51 51) (z := ↑(2*(R.loc.len*p)))
      (by simp [Instr.access];omega) (by simp [Instr.value,Op.eval,f,two_mul])
      (by rw [Int.natAbs_natCast];omega)
  have r₇ : Run I r s w (.atom (.bin 51 .add 51 36)) g y 16 :=
    atom_value (i := .bin 51 .add 51 36) (z := ↑(2*(R.loc.len*p)+R.loc.len))
      (by simp [Instr.access];omega) (by simp [Instr.value,Op.eval,g,f,e,c,b,a,Ram.set])
      (by rw [Int.natAbs_natCast];omega)
  have hy24 : y 24 = S.tmp := by simp [y,g,f,e,c,b,a,Ram.set,place.tmp]
  have r₈ : Run I r s w (.atom (.bin 51 .add 51 24)) y z 16 :=
    atom_value (i := .bin 51 .add 51 24) (z := ↑(resultAt S R p)) (by simp [Instr.access];omega)
      (by rw [Instr.value,Op.eval,hy24,hval,show y 51 = ↑(2*(R.loc.len*p)+R.loc.len) from set_same _ _ _]
          omega)
      (by rw [Int.natAbs_natCast];omega)
  have r₉ : Run I r s w (.atom (.bin 52 .add 51 36)) z i 16 :=
    atom_value (i := .bin 52 .add 51 36) (z := ↑(top S R p)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,z,y,g,f,e,c,b,a,Ram.set,hright])
      (by rw [Int.natAbs_natCast];omega)
  have r₁₀ : Run I r s w (.atom (.bin 35 .add 52 36)) i o 16 :=
    atom_value (i := .bin 35 .add 52 36) (z := ↑(top S R p+R.loc.len)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,i,z,y,g,f,e,c,b,a,Ram.set])
      (by rw [Int.natAbs_natCast];omega)
  have run := Run.seq r₁ <| Run.seq r₂ <| Run.seq r₃ <| Run.seq r₄ <| Run.seq r₅ <|
    Run.seq r₆ <| Run.seq r₇ <| Run.seq r₈ <| Run.seq r₉ r₁₀
  refine ⟨o,run,?_,?_⟩
  · constructor <;> simp [o,i,z,y,g,f,e,c,b,a,Ram.set]
  intro l hl
  simp [o,i,z,y,g,f,e,c,b,a,Ram.set,show l≠35 by omega,show l≠36 by omega,
    show l≠48 by omega,show l≠50 by omega,show l≠51 by omega,show l≠52 by omega,
    show l≠53 by omega]

end Word3.Rank.BinData
