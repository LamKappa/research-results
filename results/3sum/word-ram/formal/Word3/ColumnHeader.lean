import Word3.ColumnSetup

namespace Word3.Columns
open Word3.Ram Word3.Kron Word3.Carry

variable {x : Instance} {p d h col out ptr K i s w n b κ g : ℕ} [NeZero p]
    {m : Store} {q : Pattern d}

structure RegisterCap (s w n κ b p h d : ℕ) : Prop extends Limits s w n κ b where
  atoms : 6*(d+1) ≤ w
  pword : p ≤ w
  high : p^h ≤ w

theorem setup_run (hs : Room s w (d+1) K (cellCount p h x.c) col out)
    (hw : RegisterCap s w n κ b p h d) (hh : Header d h col out (carryWord q) m)
    (hf : Fits w m) :
    ∃ z, Run (x.tape n) (inputWords n) s w (setup b p κ) m z (setupTime κ h) ∧
      Params (d+1) b (p^h) (cellCount p h x.c) col out (carryWord q) (n^κ) n z ∧
      z 21 = (cellCount p h x.c : ℤ) ∧ z 10 = m 10 ∧
      ∀ i ≥ endAt (d+1) K, z i = m i := by
  have hlow := hs.low_s
  have htop : 66 ≤ endAt (d+1) K := hs.low
  have ha := hs.answer
  have hw' := hs.short
  have hbound := hw.shift
  have hsize := hw.input
  unfold inputWords at hsize
  obtain ⟨hd,hh,hc,ho,hq⟩ := hh
  have hh' : h ≤ w := by
    have h' := hf 11
    rwa [hh,Int.natAbs_natCast] at h'
  obtain ⟨y,hi,hz,hN,hD,h1,h2,hb,hat,h₀,hcnt,hi₁,hf₁,hf₂⟩ :=
    initial_run hs hw.toLimits hd hw.atoms
  obtain ⟨a,hpow,hH,_,hg⟩ := Stream.power_run (I := x.tape n) (l := inputWords n)
    (s := s) (w := w) (slot := 11) (dst := 11)
    (NeZero.pos p) (by omega) (by omega) (by decide) (by decide) (by omega)
    ((hf₂ _ (by decide) (by decide)).trans hh) hh' hw.pword hw.high
  have hn : a 2 = (n : ℤ) := (hg _ (by decide) (by decide)).trans hN
  have hp : a 28 = (↑(1 : ℕ) : ℤ) := (hg _ (by decide) (by decide)).trans hi₁
  have hsub : ∀ t ≤ κ, 1*n^t ≤ w := by
    intro t ht
    by_cases h : 0 < n
    · rw [Nat.one_mul]
      exact (Nat.pow_le_pow_right h ht).trans (by omega)
    · have hn : n = 0 := by omega
      subst n
      cases t with
      | zero => simp;omega
      | succ t => simp
  obtain ⟨p₀,hr,hp₀,hkeep⟩ := repeat_run (I := x.tape n) (r := inputWords n)
    (s := s) (a := 28) (b := 2) (by omega) (by omega) (by decide)
    hp hn hsub
  rw [Nat.one_mul] at hp₀
  have hmid (i : ℕ) (hi : i < 4 ∨ 8 ≤ i) (hnot : i ≠ 11) (hne : i ≠ 28) :
      p₀ i = y i := (hkeep _ hne).trans (hg _ hi hnot)
  have hu : p₀ 11 = (↑(p^h : ℕ)) := (hkeep _ (by decide)).trans hH
  have hv : p₀ 2 = (n : ℤ) := (hkeep _ (by decide)).trans hn
  have hcount : p₀ 27 = (x.c : ℤ) :=
    (hmid _ (by decide) (by decide) (by decide)).trans hcnt
  let z₁ := Ram.set p₀ 28 (↑(2*n^κ : ℕ))
  let z₂ := Ram.set z₁ 15 (cellCount p h x.c : ℤ)
  let z₃ := Ram.set z₂ 21 (cellCount p h x.c : ℤ)
  let z₄ := Ram.set z₃ 29 4
  let z₅ := Ram.set z₄ 26 (↑(2*n : ℕ))
  let z₆ := Ram.set z₅ 26 (↑(4*n : ℕ))
  let z₇ := Ram.set z₆ 29 (↑(4+4*n : ℕ))
  have htwo : p₀ 18 = 2 := (hmid _ (by decide) (by decide) (by decide)).trans h2
  have r₁ : Run (x.tape n) (inputWords n) s w (.atom (.bin 28 .mul 28 18)) p₀ z₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hp₀,htwo,Int.natCast_mul,mul_comm];rfl)
      (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run (x.tape n) (inputWords n) s w (.atom (.bin 15 .mul 11 27)) z₁ z₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₁,Ram.set,Op.eval,hu,hcount,cellCount,mul_comm])
      (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run (x.tape n) (inputWords n) s w (.atom (.copy 21 15)) z₂ z₃ 16 :=
    run_copy (by omega) (by omega) (set_same _ _ _) (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run (x.tape n) (inputWords n) s w (.atom (.const 29 4)) z₃ z₄ 16 :=
    run_const (by omega) (by change 4 ≤ w; omega)
  have r₅ : Run (x.tape n) (inputWords n) s w (.atom (.bin 26 .add 2 2)) z₄ z₅ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [Op.eval,z₄,z₃,z₂,z₁,Ram.set,hv,Nat.two_mul])
      (by rw [Int.natAbs_natCast];omega)
  have r₆ : Run (x.tape n) (inputWords n) s w (.atom (.bin 26 .add 26 26)) z₅ z₆ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,show z₅ 26 = _ from set_same _ _ _];omega)
      (by rw [Int.natAbs_natCast];omega)
  have r₇ : Run (x.tape n) (inputWords n) s w (.atom (.bin 29 .add 29 26)) z₆ z₇ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₆,z₅,z₄,Ram.set,Op.eval]) (by rw [Int.natAbs_natCast];omega)
  have hfinish : Run (x.tape n) (inputWords n) s w finishHeader p₀ z₇ 120 :=
    .seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ (.seq r₆ (.seq r₇ .skip))))))
  have ht := Run.seq hi (Run.seq hpow (Run.seq hr hfinish))
  rw [show setupTime κ h = 205+((90+39*h)+((17*κ+1)+120+1)+1)+1 by unfold setupTime;omega]
  have hlow' (j : ℕ) (hj : j ≠ 15) (hk : j ≠ 21) (hu : j ≠ 26) (hg : j < 28 ∨ 30 ≤ j) :
      z₇ j = p₀ j := by
    simp only [z₇,z₆,z₅,z₄,z₃,z₂,z₁,Ram.set,hj,hk,hu,
      show j ≠ 29 by omega,show j ≠ 28 by omega,↓reduceIte]
  have hfinal (j : ℕ) (hj : j ≠ 15) (hk : j ≠ 21) (hu : j ≠ 26)
      (hg : j < 28 ∨ 30 ≤ j) (hl : j < 4 ∨ 8 ≤ j) (hnot : j ≠ 11) : z₇ j = y j :=
    (hlow' _ hj hk hu hg).trans (hmid _ hl hnot (by omega))
  have hmid' (j : ℕ) (hj : j = 10 ∨ j = 12 ∨ j = 13 ∨ j = 14) : z₇ j = m j :=
    (hfinal _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (hf₂ _ (by omega) (by omega))
  refine ⟨z₇,ht,⟨?_,?_,(hmid' _ (by decide)).trans hc,(hmid' _ (by decide)).trans ho,
    (hmid' _ (by decide)).trans hq,?_,?_,?_,?_,?_,?_,?_,?_,set_same _ _ _⟩,
    ?_,hmid' _ (by decide),?_⟩
  · exact (hfinal _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz
  · exact (hlow' _ (by decide) (by decide) (by decide) (by decide)).trans hu
  · simp [z₇,z₆,z₅,z₄,z₃,z₂,Ram.set]
  · exact (hfinal _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hD
  · exact (hfinal _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
  · exact (hfinal _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2
  · exact (hfinal _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb
  · exact (hfinal _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hat
  · exact (hfinal _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₀
  · simp [z₇,z₆,z₅,z₄,z₃,z₂,z₁,Ram.set]
  · simp [z₇,z₆,z₅,z₄,z₃,Ram.set]
  · intro j hj
    exact (hfinal _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (hf₁.high (by omega))

end Word3.Columns
