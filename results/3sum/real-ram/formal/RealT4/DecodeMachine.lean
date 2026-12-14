import RealT4.ReadMachine

noncomputable section
namespace RealT4.Machine

/-- Counter and length are short. The only real inputs are the scale and the packed sum. -/
abbrev DIn := (ℕ × ℕ × ℝ) × ℝ
abbrev DEnv := (DIn × (ℝ × ℝ)) × ℕ
def toRead : Gate DEnv ReadIn :=
  let raw : Gate DEnv DIn := .fst L
  let t : Gate DEnv (ℝ × ℝ) := .snd L
  .pair (.pair (.nat .add (.fst (.fst raw)) (.lit 1)) R)
        (.pair (.fst (.snd (.fst raw))) (.pair (.fst t) (.add (.snd raw) (.snd t))))

def decodeP : Code DIn (List ℤ) :=
  .bind (.seq (.gate L) makeThresholds)
    (.bind (.seq (.gate (.fst (.fst L))) powerP)
      (.seq (.gate toRead) readP))

private theorem decodeCost (l b : ℕ) :
    23 + l*(50+b*10) + (120 + b*10 + l*(80+(b+1)*80)) + 1 ≤ 200*(l+1)*(b+2) := by
  nlinarith

/-- The *same* finite program includes the entire long shift ladder, bias,
comparison and read-back. A digit goes to the output list on each pass. -/
theorem decodeP_runs {M b : ℕ} {δ : ℝ} (hδ : 0 < δ) (ds : List ℤ)
    (bound : ∀ z ∈ ds, z.natAbs < 2^b)
    (hl : ds.length ≤ M) (hb : b+1 ≤ M) (hc : 2^(b+1) ≤ M) :
    Runs M decodeP ((b,ds.length,δ), δ * val (b+1) ds) ds.reverse
      (200*(ds.length+1)*(b+2)) := by
  let Z := δ * val (b+1) ds
  let t := thresholds b δ ds.length
  have r : 0 ≤ Z + t.2 ∧ Z + t.2 < t.1 := by
    have hg : good (b+1) (shifted b ds) := by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
      have h := bound z hz
      have e : (2:ℤ)^b = ((2^b:ℕ):ℤ) := by simp
      rw [pow_succ,e]
      omega
    obtain ⟨h₀,h₁⟩ := val_range hg
    have ls : (shifted b ds).length = ds.length := by simp [shifted]
    rw [ls] at h₁
    obtain ⟨he,he'⟩ := thresholds_spec b δ ds
    unfold Z t
    rw [he,he']
    exact ⟨mul_nonneg hδ.le h₀, mul_lt_mul_of_pos_left h₁ hδ⟩
  have hraw : Runs M readP ((b+1,2^b),ds.length,t.1,Z+t.2)
      ds.reverse (40+ds.length*(80+(b+1)*80)) := by
    have ht := readP_runs (bias:=2^b) hb hl hc r.1 r.2
    have hlist : read (b+1) (2^b) t.1 ds.length (Z+t.2) = ds :=
      decode_all hδ ds bound
    rwa [hlist] at ht
  apply Runs.bind (y:=t) (a:=23+ds.length*(50+b*10))
    (b:=120+b*10+ds.length*(80+(b+1)*80))
  · apply Runs.seq (y:=(b,ds.length,δ)) (a:=2) (b:=20+ds.length*(50+b*10))
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · exact makeThresholds_runs δ (by omega) hl
    · omega
  · apply Runs.bind (y:=2^b) (a:=10+b*10) (b:=100+ds.length*(80+(b+1)*80))
    · apply Runs.seq (y:=b) (a:=4) (b:=5+b*10)
      · exact .gate rfl (by simp [Gate.safe]) (by decide)
      · exact powerP_runs (by omega) ((Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.le_succ b)).trans hc)
      · omega
    · apply Runs.seq (y:=((b+1,2^b),ds.length,t.1,Z+t.2)) (a:=58)
        (b:=40+ds.length*(80+(b+1)*80))
      · refine .gate rfl ?_ (by decide)
        simp [toRead, Gate.safe, Gate.val, Arith.act]
        omega
      · exact hraw
      · omega
    · omega
  · exact decodeCost _ _

theorem decodeP_value {b : ℕ} {δ : ℝ} (hδ : 0 < δ) (ds : List ℤ)
    (bound : ∀ z ∈ ds, z.natAbs < 2^b) :
    run decodeP ((b,ds.length,δ), δ * val (b+1) ds) = ds.reverse :=
  (decodeP_runs (M:=ds.length + (b+1) + 2^(b+1)) hδ ds bound
    (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)).exact

end RealT4.Machine
