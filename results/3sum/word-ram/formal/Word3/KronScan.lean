import Word3.KronSweep

/-!
A descending in-place scan. The induction keeps the yet unread prefixes
equal to their initial values. This prevents reading back prior writes
as though they were original data.
-/

namespace Word3.Kron

open Word3.Ram

variable {I m x : Store} {s w r N a b k t : ℕ} {body : Code} {f : ℕ → ℤ}

def Item (I : Store) (r s w a b N : ℕ) (m : Store) (f : ℕ → ℤ) (body : Code) (cost : ℕ) : Prop :=
  ∀ x i, i < N → (∀ j < 9, x j = m j) → x 9 = (↑(i+1 : ℕ)) →
    x (a+i) = m (a+i) → x (b+i) = m (b+i) →
    ∃ y, Run I r s w body x y cost ∧ y 9 = (i : ℤ) ∧ y (a+i) = f i ∧
      (∀ j, j < 9 ∨ 16 ≤ j → j ≠ a+i → y j = x j)

theorem scan_loop (ha : Segment s a N) (hb : Segment s b N) (hsep : Separate a b N)
    (hitem : Item I r s w a b N m f body t)
    (hk : k ≤ N) (hl : ∀ i < 9, x i = m i) (hc : x 9 = (k : ℤ))
    (hxa : ∀ i < k, x (a+i) = m (a+i)) (hxb : ∀ i < k, x (b+i) = m (b+i)) :
    ∃ y, Run I r s w (.loop 9 body) x y (k*(t+4)+3) ∧
      (∀ i < k, y (a+i) = f i) ∧ Frame 9 a k x y := by
  have hs := ha.capacity
  induction k generalizing x with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨x, .stop (by omega) hc, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨z, hz, hz₉, hzv, hf⟩ := hitem x k hk hl hc
      (hxa _ (by omega)) (hxb _ (by omega))
    have hlow : ∀ i < 9, z i = m i := by
      have h := ha.1
      exact fun i hi => (hf i (.inl hi) (by omega)).trans (hl i hi)
    have hl₁ : ∀ i < k, z (a+i) = m (a+i) := fun i hi =>
      (hf _ (.inr (ha.upper _)) (by omega)).trans (hxa _ (by omega))
    have hl₂ : ∀ i < k, z (b+i) = m (b+i) := by
      intro i hi
      have h := hsep.symm.outside (by omega : i < N)
      exact (hf _ (.inr (hb.upper _)) (by unfold Outside at h; omega)).trans (hxb _ (by omega))
    obtain ⟨y, hy, hv, hg⟩ := ih (by omega) hlow hz₉ hl₁ hl₂
    have hr := Run.next (by omega : 9 < s) (by omega : x 9 ≠ 0) hz hy
    rw [Nat.succ_mul, show k*(t+4)+(t+4)+3 = t+(k*(t+4)+3)+4 by omega]
    refine ⟨y, hr, ?_, ?_⟩
    · intro i hi
      by_cases he : i = k
      · subst i
        exact (hg.high (ha.upper k) (.inr le_rfl)).trans hzv
      · exact hv _ (by omega)
    · intro i hi ho
      unfold Outside at ho
      exact (hg i hi (by unfold Outside; omega)).trans (hf i hi (by omega))

theorem scan_run (ha : Segment s a N) (hb : Segment s b N) (hsep : Separate a b N)
    (hsw : s ≤ w) (hn : m 4 = (N : ℤ)) (hitem : Item I r s w a b N m f body t) :
    ∃ n, Run I r s w (.seq (.atom (.copy 9 4)) (.loop 9 body)) m n (20+N*(t+4)) ∧
      (∀ i < N, n (a+i) = f i) ∧ Frame 9 a N m n := by
  have hs := ha.capacity
  let x := Ram.set m 9 (N : ℤ)
  have h₁ : Run I r s w (.atom (.copy 9 4)) m x 16 :=
    run_copy (by omega) (by omega) hn (by have := ha.2; rw [Int.natAbs_natCast]; omega)
  have hf : Fixed 9 16 m x := Fixed.update _ _ (by decide) (by decide)
  obtain ⟨n, h₂, hv, hg⟩ := scan_loop ha hb hsep hitem (le_refl N)
    (fun _ hi => hf.low hi) (set_same _ _ _)
    (fun i _ => hf.high (ha.upper i)) (fun i _ => hf.high (hb.upper i))
  rw [show 20+N*(t+4) = 16+(N*(t+4)+3)+1 by omega]
  exact ⟨n, .seq h₁ h₂, hv, (hf.frame a N).trans hg⟩

theorem copyBack_run {ptr : ℕ} {V : ℕ}
    (ha : Segment s a N) (hb : Segment s b N) (hsep : Separate a b N) (hsw : s ≤ w)
    (hptr : ptr < 4) (ha' : m ptr = (a : ℤ)) (hb' : m 3 = (b : ℤ))
    (hn : m 4 = (N : ℤ)) (hone : m 5 = 1) (hcap : Capped m b N V) (hw : V ≤ w) :
    ∃ n, Run I r s w (copyBack ptr) m n (20+N*90) ∧
      (∀ i < N, n (a+i) = m (b+i)) ∧ Frame 9 a N m n := by
  apply scan_run (body := copyItem ptr) (t := 86) (f := fun i => m (b+i)) ha hb hsep hsw hn
  intro x i hi hl hc _ hxb
  have hs := ha.capacity
  have hai := ha.index hi
  have hbi := hb.index hi
  have hlo := hb.upper i
  let x₁ := Ram.set x 9 (i : ℤ)
  let x₂ := Ram.set x₁ 14 (↑(b+i : ℕ))
  let x₃ := Ram.set x₂ 12 (m (b+i))
  let x₄ := Ram.set x₃ 14 (↑(a+i : ℕ))
  let x₅ := Ram.set x₄ (a+i) (m (b+i))
  have h₁ : Run I r s w (.atom (.bin 9 .sub 9 5)) x x₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, hc, hl 5 (by decide), hone]; omega)
      (by rw [Int.natAbs_natCast]; omega)
  have h₂ : Run I r s w (.atom (.bin 14 .add 3 9)) x₁ x₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, show x₁ 3 = _ from (set_ne _ _ (by decide : 3 ≠ 9)).trans
            ((hl _ (by decide)).trans hb'), show x₁ 9 = _ from set_same _ _ _, Int.natCast_add])
      (by rw [Int.natAbs_natCast]; omega)
  have h₃ : Run I r s w (.atom (.load 12 14)) x₂ x₃ 16 :=
    run_load (by omega) (by omega) hbi (set_same _ _ _)
      ((set_ne _ _ (by omega : b+i ≠ 14)).trans ((set_ne _ _ (by omega : b+i ≠ 9)).trans hxb))
      ((hcap _ hi).trans hw)
  have hpx : x₃ ptr = (a : ℤ) := (set_ne _ _ (by omega : ptr ≠ 12)).trans
    ((set_ne _ _ (by omega : ptr ≠ 14)).trans
      ((set_ne _ _ (by omega : ptr ≠ 9)).trans ((hl _ (by omega)).trans ha')))
  have h₄ : Run I r s w (.atom (.bin 14 .add ptr 9)) x₃ x₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, hpx, show x₃ 9 = (i : ℤ) by simp [x₃, x₂, x₁, Ram.set], Int.natCast_add])
      (by rw [Int.natAbs_natCast]; omega)
  have h₅ : Run I r s w (.atom (.store 14 12)) x₄ x₅ 16 :=
    run_store (by omega) (by omega) hai (set_same _ _ _)
      ((set_ne _ _ (by decide : 12 ≠ 14)).trans (set_same _ _ _)) ((hcap _ hi).trans hw)
  have hf : Fixed 12 16 x₁ x₄ :=
    (Fixed.update _ _ (by decide : 12 ≤ 14) (by decide : 14 < 16)).trans
      ((Fixed.update _ _ (by decide : 12 ≤ 12) (by decide : 12 < 16)).trans
        (Fixed.update _ _ (by decide : 12 ≤ 14) (by decide : 14 < 16)))
  have hlow := ha.upper i
  refine ⟨x₅, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ .skip)))),
    (set_ne _ _ (by omega : 9 ≠ a+i)).trans
      ((hf.low (by decide : 9 < 12)).trans (set_same _ _ _)), set_same _ _ _, ?_⟩
  intro j hj hne
  exact (set_ne _ _ hne).trans ((hf j (by omega)).trans (set_ne _ _ (by omega : j ≠ 9)))

end Word3.Kron
