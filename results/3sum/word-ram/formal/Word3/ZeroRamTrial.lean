import Word3.ZeroRamLoops
import Word3.ZeroRamRoots

/-!
A trial first evaluates the unit test. Only the successful arm computes two
channel values. Both results are placed in scratch before overwriting either
output, so all three expressions read the same snapshot.
-/

namespace Word3.Zero.Low

open Word3.Ram

def commit (p out : ℕ) (l r : Expr) : Code :=
  .seq (l.code p) (.seq (r.code (p+1))
    (.seq (.atom (.copy out p)) (.atom (.copy (out+1) (p+1)))))

def trial (p out : ℕ) (test l r : Expr) : Code :=
  .seq (test.code p) (.test p (commit p out l r) .skip)

def trialPrice (test l r : Expr) := test.work + l.work + r.work + 39

def trialDepth (test l r : Expr) := max test.height (max l.height (1+r.height))

variable {p out k base r s w : ℕ} {I m : Store} {l x y : Expr}

theorem commit_run (hlo : out+1 < p) (hx : Expr.Safe p w m x)
    (hy : Expr.Safe p w m y) (hsx : p+x.height ≤ s) (hsy : p+1+y.height ≤ s) :
    ∃ n t, Run I r s w (commit p out x y) m n t ∧ t ≤ x.work + y.work + 35 ∧
      n out = x.value m ∧ n (out+1) = y.value m ∧
      ∀ i < p, i ≠ out → i ≠ out+1 → n i = m i := by
  obtain ⟨a, t, h₁, ht, ha, hf⟩ := Expr.execute (I := I) (r := r) hx hsx
  obtain ⟨hy', he⟩ := hy.move (Nat.le_succ p) hf
  obtain ⟨b, u, h₂, hu, hb, hg⟩ := Expr.execute (I := I) (r := r) hy' hsy
  have hb₁ : b p = x.value m := (hg p (by omega)).trans ha
  have hb₂ : b (p+1) = y.value m := hb.trans he
  have hpos := y.height_pos
  let j := Instr.copy out p
  let q := Instr.copy (out+1) (p+1)
  let c := j.step I b
  have h₃ : Run I r s w (.atom j) b c 16 := by
    apply Run.atom
    · exact ⟨by omega, by omega⟩
    · change (b p).natAbs ≤ w
      rw [hb₁]
      exact hx.width
  have hc : c (p+1) = y.value m := (set_ne _ _ (by omega : p+1 ≠ out)).trans hb₂
  have h₄ : Run I r s w (.atom q) c (q.step I c) 16 := by
    apply Run.atom
    · exact ⟨by omega, by omega⟩
    · change (c (p+1)).natAbs ≤ w
      rw [hc]
      exact hy.width
  refine ⟨_, _, .seq h₁ (.seq h₂ (.seq h₃ h₄)), by omega, ?_, ?_, ?_⟩
  · exact (set_ne _ _ (by omega : out ≠ out+1)).trans ((set_same _ _ _).trans hb₁)
  · exact (set_same _ _ _).trans hc
  · intro i hi h₅ h₆
    exact (set_ne _ _ h₆).trans ((set_ne _ _ h₅).trans ((hg i (by omega)).trans (hf i hi)))

theorem trial_stage {C : Context base out} {test : Expr} (hp : p = counter out k)
    (hs : p + trialDepth test x y ≤ s)
    (hh : ∀ m, C.Fixed m → C.Valid k m →
      Expr.Safe p w m test ∧ Expr.Safe p w m x ∧ Expr.Safe p w m y ∧
      (test.value m = 0 → x.value m = C.left ∧ y.value m = C.right) ∧
      (C.Hit k m → test.value m = 0)) :
    C.Stage I r s w k (trial p out test x y) (trialPrice test x y) := by
  intro m hf hv
  obtain ⟨hc, hx, hy, hpass, hhit⟩ := hh m hf hv
  have hlo : out+1 < p := by unfold counter at hp; omega
  have hpos := test.height_pos
  unfold trialDepth at hs
  obtain ⟨a, t, h₁, ht, ha, hfm⟩ :=
    Expr.execute (I := I) (r := r) (s := s) hc (by omega)
  by_cases hzero : a p = 0
  · obtain ⟨hxa, he₁⟩ := hx.move (Nat.le_refl p) hfm
    obtain ⟨hya, he₂⟩ := hy.move (Nat.le_refl p) hfm
    obtain ⟨b, u, h₂, hu, hb₁, hb₂, hfa⟩ :=
      commit_run (I := I) (r := r) (s := s) hlo hxa hya (by omega) (by omega)
    have h₃ : Run I r s w (.test p (commit p out x y) .skip) a b (u+3) := by
      apply Run.test (by omega)
      simpa only [hzero, ↓reduceIte] using h₂
    obtain ⟨hex, hey⟩ := hpass (ha.symm.trans hzero)
    refine ⟨b, _, .seq h₁ h₃, by unfold trialPrice; omega, ?_, ?_, ?_⟩
    · intro i hi
      exact (hfa i (by omega) (by omega) (by omega)).trans
        ((hfm i (by omega)).trans (hf i hi))
    · intro i hi
      unfold counter at hp ⊢
      exact (hfa _ (by omega) (by omega) (by omega)).trans (hfm _ (by omega))
    · exact fun _ => ⟨hb₁.trans (he₁.trans hex), hb₂.trans (he₂.trans hey)⟩
  · have h₂ : Run I r s w (.test p (commit p out x y) .skip) a a (1+3) := by
      apply Run.test (by omega)
      simp only [hzero, ↓reduceIte]
      exact .skip
    refine ⟨a, _, .seq h₁ h₂, by unfold trialPrice; omega, ?_, ?_, ?_⟩
    · exact fun i hi => (hfm i (by omega)).trans (hf i hi)
    · intro i hi
      unfold counter at hp ⊢
      exact hfm _ (by omega)
    · rintro (hg | hh')
      · exact ⟨(hfm _ (by omega)).trans hg.1, (hfm _ (by omega)).trans hg.2⟩
      · exact False.elim (hzero (ha.trans (hhit hh')))

end Word3.Zero.Low
