import RealT4.RowCode

namespace RealT4.Sphere
open RealT4.Machine

def extra (r : ℕ) := r * slack r^5

theorem root_le_bits (r : ℕ) : root r ≤ bits r := Nat.succ_le_succ (Nat.sqrt_le_self _)

theorem slack_upper {r : ℕ} (hr : 0 < r) : slack r ≤ 2*r := by
  have he := Nat.pow_le_pow_right (by decide : 0<2) (root_le_bits r)
  rw [bits,pow_succ] at he
  unfold slack
  have := Nat.log2_self_le hr.ne'
  omega

theorem extra_pos {r : ℕ} (hr : 0 < r) : 0 < extra r :=
  Nat.mul_pos hr (Nat.pow_pos (slack_pos r))

theorem stretch_le {r : ℕ} (hr : 0 < r) : slack r ≤ extra r := by
  exact (show slack r ≤ slack r ^ 5 by
    simpa using Nat.pow_le_pow_right (slack_pos r) (show 1 ≤ 5 by decide)).trans
    (Nat.le_mul_of_pos_left _ hr)

/-- Construct (root r,height r). All logarithms and square roots are short-word loops. -/
def rootP : Code WordArg (ℕ × ℕ) :=
  .bind logP
    (.bind (.seq (.gate (.pair (.fst L) R)) sqrtP)
      (.gate (.pair (.nat .add R (.lit 1))
        (.nat .add (.nat .div (.snd L) (.nat .add R (.lit 1))) (.lit 1)))))

variable {M h r : ℕ}

theorem SpecHeight (c : Spec M h) (hr : 0 < r) (hm : r ≤ M) : bits r ≤ h :=
  (Nat.log2_lt hr.ne').mpr (hm.trans_lt c.full)

theorem root_runs (c : Spec M h) (hr : 0 < r) (hm : r ≤ M) :
    Runs M rootP (h,r) (root r,height r) (65+h*105) := by
  have hb := SpecHeight c hr hm
  have hs := (root_le_bits r).trans hb
  have hq := (height_le r).trans hs
  apply Runs.bind (y:=r.log2) (a:=12+h*60) (b:=50+h*45)
  · exact logP_runs c.two c.depth hm (hm.trans_lt c.full)
  · apply Runs.bind (y:=r.log2.sqrt) (a:=14+h*45) (b:=30)
    · apply Runs.seq (y:=(h,r.log2)) (a:=7) (b:=6+h*45)
      · exact .gate rfl (by simp [Gate.safe]) (by decide)
      · exact sqrtP_runs c.depth ((Nat.log2_le_self _).trans hm)
          (le_trans (Nat.le_succ _) hs)
      · omega
    · refine .gate rfl ?_ (by decide)
      simp only [Gate.safe,Gate.val,Arith.act,true_and]
      have h₁ : 1 ≤ M := le_trans (by decide) c.two
      have h₂ : r.log2.sqrt.add 1 ≤ M := hs.trans c.depth
      have h₃ : r.log2.div (r.log2.sqrt.add 1) ≤ M :=
        (Nat.div_le_self _ _).trans ((Nat.log2_le_self _).trans hm)
      have h₄ : (r.log2.div (r.log2.sqrt.add 1)).add 1 ≤ M := hq.trans c.depth
      simp only [h₁,h₂,h₃,h₄,true_and]
    · omega
  · omega

abbrev Radix := ℕ × ℕ
def rowParamsP : Code WordArg Radix :=
  .seq rootP (.bind (.seq (.gate L) powerP) (.gate (.pair R (.snd L))))

theorem rowParams_runs (c : Spec M h) (hr : 0 < r) (hm : r ≤ M) (hw : extra r ≤ M) :
    Runs M rowParamsP (h,r) (slack r,height r) (90+h*115) := by
  have hs := (root_le_bits r).trans (SpecHeight c hr hm)
  apply Runs.seq (y:=(root r,height r)) (a:=65+h*105) (b:=22+h*10)
  · exact root_runs c hr hm
  · apply Runs.bind (y:=slack r) (a:=9+h*10) (b:=9)
    · apply Runs.seq (y:=root r) (a:=2) (b:=5+root r*10)
      · exact .gate rfl (by simp [Gate.safe]) (by decide)
      · exact powerP_runs (hs.trans c.depth) ((stretch_le hr).trans hw)
      · omega
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · omega
  · omega

abbrev Params := Radix × ℕ
def capacityP : Code (ℕ × Radix) ℕ :=
  let s : Gate (ℕ × Radix) ℕ := .fst R
  let a := Gate.nat .mul L s
  let b := Gate.nat .mul a s
  let c := Gate.nat .mul b s
  let d := Gate.nat .mul c s
  .gate (.nat .mul d s)

theorem capacity_runs (hw : extra r ≤ M) :
    Runs M capacityP (r,slack r,height r) (extra r) 36 := by
  have ok : ∀ j ≤ 5, r*slack r^j ≤ M := fun j hj =>
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (slack_pos r) hj)).trans hw
  refine .gate ?_ ?_ (by decide)
  · change r*slack r*slack r*slack r*slack r*slack r = _
    unfold extra; ring
  · have a := ok 1 (by decide)
    have b := ok 2 (by decide)
    have c := ok 3 (by decide)
    have d := ok 4 (by decide)
    have e := ok 5 (by decide)
    simp only [pow_succ,pow_zero,mul_one,← Nat.mul_assoc] at a b c d e
    simp only [Gate.safe,Gate.val,Arith.act,true_and]
    exact ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩

def paramsP : Code WordArg Params :=
  .bind rowParamsP
    (.bind (.seq (.gate (.pair (.snd L) R)) capacityP) (.gate (.pair (.snd L) R)))

def params (r : ℕ) : Params := ((slack r,height r),extra r)

theorem params_runs (c : Spec M h) (hr : 0 < r) (hm : r ≤ M) (hw : extra r ≤ M) :
    Runs M paramsP (h,r) (params r) (150+h*115) := by
  apply Runs.bind (y:=(slack r,height r)) (a:=90+h*115) (b:=55)
  · exact rowParams_runs c hr hm hw
  · apply Runs.bind (y:=extra r) (a:=44) (b:=8)
    · exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 7)) (capacity_runs hw)
        (by omega)
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · omega
  · omega

end RealT4.Sphere
