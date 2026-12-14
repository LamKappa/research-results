import RealT4.Chips
noncomputable section
namespace RealT4.Machine

abbrev MulIn := ℕ × ℤ × ℝ
abbrev MulSt := ℕ × ℝ × ℝ

def mulStep (z : MulSt) : MulSt :=
  (z.1 / 2, z.2.1 + z.2.1, if z.1%2 = 0 then z.2.2 else z.2.2 + z.2.1)

def mulTrace (a : ℕ) (x : ℝ) : ℕ → MulSt
  | 0 => (a,x,0)
  | k+1 => mulStep (mulTrace a x k)

theorem mulTrace_inv (a : ℕ) (x : ℝ) (k : ℕ) :
    (mulTrace a x k).1 = a/(2^k) ∧
    ((mulTrace a x k).1:ℝ)*(mulTrace a x k).2.1 + (mulTrace a x k).2.2 = (a:ℝ)*x := by
  induction k with
  | zero => simp [mulTrace]
  | succ k ih =>
    rw [mulTrace]
    constructor
    · change (mulTrace a x k).1/2 = _
      rw [ih.1, Nat.div_div_eq_div_mul, pow_succ]
    · rw [← ih.2]
      generalize mulTrace a x k = z
      simp only [mulStep]
      split
      · have h : ((z.1/2:ℕ):ℝ)*2=(z.1:ℝ) := by
          exact_mod_cast (show z.1/2*2=z.1 by omega)
        rw [← h]; ring
      · have h : ((z.1/2:ℕ):ℝ)*2+1=(z.1:ℝ) := by
          exact_mod_cast (show z.1/2*2+1=z.1 by omega)
        rw [← h]; ring

def ms : Gate (MulIn × ℕ × MulSt) MulSt :=
  let z : Gate (MulIn × ℕ × MulSt) MulSt := state
  let w := z.fst
  let t := z.snd.fst
  let u := z.snd.snd
  .pair (.nat .div w (.lit 2)) (.pair (.add t t)
    (.branch (.eqn (.nat .mod w (.lit 2)) (.lit 0)) u (.add u t)))

def scaleP : Code MulIn ℝ :=
  let x : Gate MulIn ℝ := .snd R
  let v : Gate (MulIn × MulSt) ℝ := .snd (.snd R)
  .bind (.loop L (.pair (.mag (.fst R)) (.pair x (.sub x x))) (.gate ms))
    (.gate (.branch (.neg (.fst (.snd L))) (.sub (.sub v v) v) v))

theorem scaleP_runs {M k : ℕ} {w : ℤ} (x : ℝ)
    (hk : k ≤ M) (h₂ : 2 ≤ M) (hw : w.natAbs ≤ M) (hb : w.natAbs < 2^k) :
    Runs M scaleP (k,w,x) ((w:ℝ)*x) (60+k*80) := by
  let v := mulTrace w.natAbs x
  have hx : (v k).2.2 = (w.natAbs:ℝ)*x := by
    obtain ⟨he,hh⟩ := mulTrace_inv w.natAbs x k
    rw [he, Nat.div_eq_of_lt hb, Nat.cast_zero, zero_mul, zero_add] at hh
    exact hh
  apply Runs.bind (y:=v k) (a:=25+k*80) (b:=30)
  · apply Runs.loop v (fun _ => 77)
    · rfl
    · exact hk
    · simp [v, Gate.val, mulTrace]
    · simp [Gate.safe]
    · simp [Gate.safe]
    · intro i _
      have hi : (v i).1 ≤ M := by
        rw [show (v i).1 = w.natAbs/2^i from (mulTrace_inv _ x _).1]
        exact le_trans (Nat.div_le_self _ _) hw
      refine .gate ?_ ?_ (by decide)
      · change ((v i).1 / 2, (v i).2.1+(v i).2.1, if decide ((v i).1%2=0)
          then (v i).2.2 else (v i).2.2+(v i).2.1) = mulStep (v i)
        simp [mulStep]
      · simp [ms, Gate.safe, Gate.val, Arith.act]
        have hd : (v i).1.div 2 ≤ M := (Nat.div_le_self _ _).trans hi
        have hm : (v i).1.mod 2 ≤ M := (Nat.mod_le _ _).trans hi
        omega
    · simp [Gate.size]
  · refine .gate ?_ (by simp [Gate.safe]) (by decide)
    change (if decide (w<0) then (v k).2.2-(v k).2.2-(v k).2.2 else (v k).2.2) = _
    rw [hx]
    simp only [decide_eq_true_eq, sub_self, zero_sub]
    split
    · have he : (w:ℝ) = -(w.natAbs:ℝ) := by exact_mod_cast (show w=-(w.natAbs:ℤ) by omega)
      rw [he]; ring
    · have he : (w:ℝ) = (w.natAbs:ℝ) := by
        rw [← Int.cast_natCast, show (w.natAbs:ℤ) = w by omega]
      rw [he]
  · omega

end RealT4.Machine
