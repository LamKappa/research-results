import Word3.ColumnLayout

/-! Gather a stripe from a column-major matrix directly into the terminal
    tape. The source cursor stays at the beginning of each column. -/
namespace Word3.Columns
open Word3.Ram Word3.Kron Word3.Zero.Low

variable {I m n : Store} {s w r count i col p k : ℕ}

structure FetchRegs (count i col p k : ℕ) (m : Store) : Prop where
  stride : m 15 = (count : ℤ)
  one : m 17 = 1
  index : m 21 = (i : ℤ)
  column : m 22 = (col : ℤ)
  output : m 23 = (p : ℤ)
  remain : m 24 = (k : ℤ)
  zero : m 25 = 0

theorem fetch_step (hslot : base ≤ p) (hsep : p+2 ≤ col) (hs : col+count ≤ s)
    (hw : s ≤ w) (hi : i < count) (hk : k ≤ w)
    (h : FetchRegs count i col p (k+1) m) (hfit : Fits w m) :
    ∃ n, Run I r s w fetch m n 137 ∧
      FetchRegs count i (col+count) (p+2) k n ∧
      n p = m (col+i) ∧ n (p+1) = 0 ∧ Guard p (p+2) m n := by
  have hlo : 64 ≤ p := hslot
  let z₁ := Ram.set m 26 (↑(col+i : ℕ))
  let z₂ := Ram.set z₁ 27 (m (col+i))
  let z₃ := Ram.set z₂ p (m (col+i))
  let z₄ := Ram.set z₃ 23 (↑(p+1 : ℕ))
  let z₅ := Ram.set z₄ (p+1) 0
  let z₆ := Ram.set z₅ 23 (↑(p+2 : ℕ))
  let z₇ := Ram.set z₆ 22 (↑(col+count : ℕ))
  let z₈ := Ram.set z₇ 24 (k : ℤ)
  have r₁ : Run I r s w (.atom (.bin 26 .add 22 21)) m z₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,h.column,h.index,Int.natCast_add]) (by rw [Int.natAbs_natCast]; omega)
  have r₂ : Run I r s w (.atom (.load 27 26)) z₁ z₂ 16 :=
    run_load (by omega) (by omega) (by omega : col+i < s) (set_same _ _ _)
      (set_ne _ _ (by omega)) (hfit _)
  have r₃ : Run I r s w (.atom (.store 23 27)) z₂ z₃ 16 :=
    run_store (by omega) (by omega) (by omega : p < s) (by simp [z₂,z₁,Ram.set,h.output])
      (set_same _ _ _) (hfit _)
  have hf₃ : ∀ j < 26, z₃ j = m j := by
    intro j hj
    exact (set_ne _ _ (by omega : j ≠ p)).trans ((set_ne _ _ (by omega : j ≠ 27)).trans
      (set_ne _ _ (by omega : j ≠ 26)))
  have r₄ : Run I r s w (.atom (.bin 23 .add 23 17)) z₃ z₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hf₃ 23 (by decide),hf₃ 17 (by decide),h.output,h.one]; omega)
      (by rw [Int.natAbs_natCast]; omega)
  have r₅ : Run I r s w (.atom (.store 23 25)) z₄ z₅ 16 :=
    run_store (by omega) (by omega) (by omega : p+1 < s) (set_same _ _ _)
      ((set_ne _ _ (by decide : 25 ≠ 23)).trans ((hf₃ _ (by decide)).trans h.zero))
      (Nat.zero_le _)
  have hf₅ : ∀ j < 26, j ≠ 23 → z₅ j = m j := by
    intro j hj hne
    exact (set_ne _ _ (by omega : j ≠ p+1)).trans ((set_ne _ _ hne).trans (hf₃ j hj))
  have r₆ : Run I r s w (.atom (.bin 23 .add 23 17)) z₅ z₆ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,show z₅ 23 = (↑(p+1 : ℕ)) from
        (set_ne _ _ (by omega : 23 ≠ p+1)).trans (set_same _ _ _),
        hf₅ _ (by decide) (by decide),h.one]; omega)
      (by rw [Int.natAbs_natCast]; omega)
  have r₇ : Run I r s w (.atom (.bin 22 .add 22 15)) z₆ z₇ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₆,Ram.set,Op.eval,hf₅ 22 (by decide) (by decide),hf₅ 15 (by decide) (by decide),
        h.stride,h.column]) (by rw [Int.natAbs_natCast]; omega)
  have r₈ : Run I r s w (.atom (.bin 24 .sub 24 17)) z₇ z₈ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₇,z₆,Ram.set,Op.eval,hf₅ 24 (by decide) (by decide),hf₅ 17 (by decide) (by decide),
        h.remain,h.one]) (by rwa [Int.natAbs_natCast])
  have hfinal : Guard p (p+2) m z₈ := by
    intro j hj
    unfold stable base at hj
    exact (set_ne _ _ (by omega : j ≠ 24)).trans ((set_ne _ _ (by omega : j ≠ 22)).trans
      ((set_ne _ _ (by omega : j ≠ 23)).trans ((set_ne _ _ (by omega : j ≠ p+1)).trans
        ((set_ne _ _ (by omega : j ≠ 23)).trans ((set_ne _ _ (by omega : j ≠ p)).trans
          ((set_ne _ _ (by omega : j ≠ 27)).trans (set_ne _ _ (by omega : j ≠ 26))))))))
  refine ⟨z₈,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ (.seq r₆ (.seq r₇ (.seq r₈ .skip))))))),
    ⟨(hfinal.stable (.inl (by decide))).trans h.stride,
    (hfinal.stable (.inl (by decide))).trans h.one,(hfinal.stable (.inl (by decide))).trans h.index,
    ?_,?_,set_same _ _ _,(hfinal.stable (.inr (.inl rfl))).trans h.zero⟩,?_,?_,hfinal⟩
  · simp [z₈,z₇,Ram.set]
  · simp [z₈,z₇,z₆,Ram.set]
  · exact (set_ne _ _ (by omega : p ≠ 24)).trans ((set_ne _ _ (by omega : p ≠ 22)).trans
      ((set_ne _ _ (by omega : p ≠ 23)).trans ((set_ne _ _ (by omega : p ≠ p+1)).trans
        ((set_ne _ _ (by omega : p ≠ 23)).trans (set_same _ _ _)))))
  · exact (set_ne _ _ (by omega : p+1 ≠ 24)).trans ((set_ne _ _ (by omega : p+1 ≠ 22)).trans
      ((set_ne _ _ (by omega : p+1 ≠ 23)).trans (set_same _ _ _)))

theorem fetch_loop {xs : List ℤ}
    (hslot : base ≤ p) (hsep : p+2*xs.length ≤ col)
    (hs : col+xs.length*count ≤ s) (hw : s ≤ w) (hi : i < count) (hk : xs.length ≤ w)
    (h : FetchRegs count i col p xs.length m) (hfit : Fits w m) (hx : Stripe m col count i xs) :
    ∃ n, Run I r s w (.loop 24 fetch) m n (141*xs.length+3) ∧
      n 22 = (↑(col+xs.length*count : ℕ)) ∧ n 23 = (↑(p+2*xs.length : ℕ)) ∧
      Packet.Has n p (Emit.raw xs) ∧ Guard p (p+2*xs.length) m n := by
  have hlo : 64 ≤ p := hslot
  induction xs generalizing p col m with
  | nil =>
    exact ⟨m, .stop (by omega) h.remain, by simpa using h.column,
      by simpa using h.output, trivial, Guard.refl _ _ _⟩
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul xs.length] at hs
    rw [List.length_cons] at hsep hk
    obtain ⟨y,h₁,hy,hp,hz,hf⟩ := fetch_step (I := I) (r := r) (k := xs.length)
      hslot (by omega) (s := s) (by omega) hw hi (by omega) h hfit
    have htop : m (col+i) = x := by
      have hh := hx 0 (by simp)
      rw [Nat.zero_mul,Nat.add_zero] at hh
      exact hh
    obtain ⟨_,hrest⟩ := Stripe.split (xs := [x]) (ys := xs) hx
    have htail : Stripe y (col+count) count i xs := by
      rw [List.length_singleton,Nat.one_mul] at hrest
      exact hrest.move fun j hj => hf.high (by unfold base; omega) (by omega)
    obtain ⟨n,h₂,hn,ho,ht,hg⟩ := ih (by unfold base; omega) (by omega) (by omega) (by omega)
      hy (h₁.safe hfit) htail (by omega)
    have hmore : m 24 ≠ 0 := by rw [h.remain,List.length_cons]; omega
    have hrun := Run.next (by omega : 24 < s) hmore h₁ h₂
    rw [List.length_cons,show 141*(xs.length+1)+3 = 137+(141*xs.length+3)+4 by omega,
      Nat.succ_mul xs.length, show col+(xs.length*count+count) = col+count+xs.length*count by omega,
      show p+2*(xs.length+1) = p+2+2*xs.length by omega]
    refine ⟨n,hrun,hn,ho,⟨?_,?_,ht⟩,hf.next hg (by omega) (by omega)⟩
    · exact (hg p (.inr ⟨hslot,.inl (by omega)⟩)).trans (hp.trans htop)
    · exact (hg (p+1) (.inr ⟨by unfold base; omega,.inl (by omega)⟩)).trans hz

end Word3.Columns
