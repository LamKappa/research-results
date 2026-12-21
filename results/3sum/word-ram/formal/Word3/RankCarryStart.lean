import Word3.RankRawResult
import Word3.RankRelocate

/-! Enumerate the actual carry words from the input digit length. The
counter and current word live below the translated projection program. -/

namespace Word3.Rank.AllCarries
open Word3.Ram Word3.Carry DotRam Raw
variable {d n κ b z i s w : ℕ} {m : Store}

def patternOf (d code : ℕ) : Pattern d := fun i => decide (bit code i.val = 1)

theorem pattern_bits (q : Pattern d) : patternOf d (bits q) = q := by
  funext i
  simp [patternOf,bits_bit,atPos,i.isLt]

theorem bits_pattern (hi : i < 2^d) : bits (patternOf d i) = i := by
  induction d generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [bits,this]
  | succ d ih =>
    have ht : (Fin.tail (patternOf (d+1) i) : Pattern d) = patternOf d (i/2) := by
      funext k
      simp only [Fin.tail,patternOf,bit,Fin.val_succ,pow_succ' 2,Nat.div_div_eq_div_mul]
    have hq : i/2 < 2^d := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rw [← pow_succ];exact hi)
    have hbit : (patternOf (d+1) i 0).toNat = i%2 := by
      have := Nat.mod_lt i (by decide : 0 < 2)
      by_cases h : i%2=1
      · simp [patternOf,bit,h]
      · simp [patternOf,bit,show i%2=0 by omega]
    rw [bits,ht,ih hq,hbit]
    exact Nat.mod_add_div _ _

def twice : Code :=
  Raw.next (.bin 3 .add 3 3) (.atom (.bin 2 .sub 2 4))

def setCounter : Code :=
  Raw.next (.const 4 1) <|
  Raw.next (.bin 2 .sub 0 4) <|
  Raw.next (.const 3 1) <|
  .seq (.loop 2 twice) <|
  Raw.next (.copy 2 3) <|
  .atom (.const 3 0)

def begin (b κ : ℕ) : Code :=
  .seq (setShift κ) (.seq (widthCode b) setCounter)

structure Header (d i : ℕ) (m : Store) : Prop where
  left : m 2 = ↑(2^d-i)
  mask : m 3 = i
  one : m 4 = 1

theorem double_run (I : Store) (r : ℕ) (hs : 5 ≤ s)
    (hm : i+z=d) (h2 : 2^d ≤ w) (h0 : m 2 = z) (h1 : m 3 = ↑(2^i : ℕ))
    (h4 : m 4 = 1) :
    ∃ out, Run I r s w (.loop 2 twice) m out (37*z+3) ∧ out 3 = ↑(2^d : ℕ) ∧ out 4 = 1 := by
  induction z generalizing m i with
  | zero =>
    have hi : i=d := by omega
    subst i
    exact ⟨m,.stop (by omega) (by simpa using h0),h1,h4⟩
  | succ z ih =>
    have hval := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : i+1 ≤ d)).trans h2
    have hcount := (Nat.lt_two_pow_self (n := d)).trans_le h2
    let u := set m 3 (↑(2^(i+1) : ℕ) : ℤ)
    let v := set u 2 z
    have r1 : Run I r s w (.atom (.bin 3 .add 3 3)) m u 16 :=
      atom_value (i := .bin 3 .add 3 3) (z := ↑(2^(i+1) : ℕ))
        (by simp [Instr.access];omega)
        (by rw [Instr.value,Op.eval,h1,pow_succ];omega)
        (by rw [Int.natAbs_natCast];exact hval)
    have r2 : Run I r s w (.atom (.bin 2 .sub 2 4)) u v 16 :=
      atom_value (i := .bin 2 .sub 2 4) (z := ↑z) (by simp [Instr.access];omega)
        (by simp [Instr.value,Op.eval,u,Ram.set,h0,h4]) (by rw [Int.natAbs_natCast];omega)
    obtain ⟨out,rr,he,hf⟩ := ih (m := v) (i := i+1) (by omega) (set_same _ _ _)
      ((set_ne _ _ (by decide)).trans (set_same _ _ _)) (by simp [v,u,Ram.set,h4])
    rw [show 37*z.succ+3 = 33+(37*z+3)+4 by omega]
    exact ⟨out,.next (by omega) (by rw [h0];omega) (.seq r1 r2) rr,he,hf⟩


theorem setCounter_run (I : Store) (r : ℕ) (hs : 5 ≤ s) (h2 : 2^d ≤ w)
    (hm : m 0 = ↑(d+1)) :
    ∃ out, Run I r s w setCounter m out (37*d+88) ∧ Header d 0 out := by
  have hpos := (Nat.two_pow_pos d).trans_le h2
  have hcount := (Nat.lt_two_pow_self (n := d)).trans_le h2
  let u := set m 4 1
  let v := set u 2 d
  let z := set v 3 1
  have r₁ : Run I r s w (.atom (.const 4 1)) m u 16 :=
    atom_value (i := .const 4 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  have r₂ : Run I r s w (.atom (.bin 2 .sub 0 4)) u v 16 :=
    atom_value (i := .bin 2 .sub 0 4) (z := ↑d) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u,Ram.set,hm]) (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.const 3 1)) v z 16 :=
    atom_value (i := .const 3 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  obtain ⟨g,rg,hg,h4⟩ := double_run (m := z) (i := 0) (z := d) I r hs (by omega) h2
    (by simp [z,v,Ram.set]) (by simp [z]) (by simp [z,v,u,Ram.set])
  let v₁ := set g 2 (↑(2^d : ℕ) : ℤ)
  let v₂ := set v₁ 3 0
  have r₄ : Run I r s w (.atom (.copy 2 3)) g v₁ 16 :=
    atom_value (i := .copy 2 3) (z := ↑(2^d : ℕ)) (by simp [Instr.access];omega) hg
      (by rw [Int.natAbs_natCast];omega)
  have r₅ : Run I r s w (.atom (.const 3 0)) v₁ v₂ 16 :=
    atom_value (i := .const 3 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have rr := Run.seq r₁ <| Run.seq r₂ <| Run.seq r₃ <| Run.seq rg <| Run.seq r₄ r₅
  rw [show 37*d+88 = 16+(16+(16+(37*d+3+(16+16+1)+1)+1)+1)+1 by omega]
  refine ⟨v₂,rr,?_⟩
  constructor <;> simp [v₂,v₁,Ram.set,h4]

theorem begin_run (x : Instance) (hs : 17 ≤ s) (hb : 2 ≤ b) (hbw : b ≤ w)
    (hu : 4*n^κ ≤ w) (hr : inputWords n ≤ w) (hc : Count b (4*n^κ) d)
    (h2 : 2^d ≤ w) (m : Store) :
    ∃ out, Run (x.tape n) (inputWords n) s w (begin b κ) m out (17*κ+74*d+247) ∧
      Header d 0 out := by
  have hlen : inputWords n = 4+5*n := rfl
  have hd := (Nat.lt_two_pow_self (n := d)).trans_le h2
  obtain ⟨u,r₁,_,h₂,_,_⟩ := setShift_run (n := n) (κ := κ) (r := inputWords n)
    (x.tape n) hs (by omega) (by omega : 1 ≤ w) (by omega) rfl (by omega) m
  obtain ⟨v,r₂,hv,_⟩ := width_run (x.tape n) (inputWords n) s w hs hb hbw
    (by omega) hu (by omega) hc h₂
  obtain ⟨out,r₃,he⟩ := setCounter_run (x.tape n) (inputWords n) (by omega : 5 ≤ s) h2 hv
  have rr := Run.seq r₁ (Run.seq r₂ r₃)
  rw [show 17*κ+74*d+247 = κ*17+52+(37*d+105+(37*d+88)+1)+1 by omega]
  exact ⟨_,rr,he⟩

end Word3.Rank.AllCarries
