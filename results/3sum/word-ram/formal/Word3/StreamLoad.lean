import Word3.StreamScatter

namespace Word3.Stream.Scatter
open Word3.Ram Word3.Kron Word3.Trie.Batch

variable {I m n : Store} {s w l top count W k : ℕ} {code : ℕ → ℕ} {val : ℕ → ℤ}

theorem scatter_loop (h : Space s w top count W) (g : Good top count W code val)
    (hsrc : m 2 = (top : ℤ)) (hcnt : m 4 = (k : ℤ)) (hone : m 28 = 1)
    (hi : Installed m top count code val) (hwr : Written top count code val k m)
    (hk : k ≤ count) :
    ∃ n, Run I l s w (.loop 4 addRecord) m n (158*k+3) ∧
      Written top count code val 0 n ∧ Fixed 4 top m n := by
  have hs := h.words
  have hlo := h.low
  induction k generalizing m with
  | zero =>
    exact ⟨m,.stop (by omega) hcnt,hwr,Fixed.refl _ _ _⟩
  | succ k ih =>
    obtain ⟨x,h₁,hx,hv,hf⟩ := step_run (I := I) (l := l) h g hsrc hcnt hone hi hwr hk
    have hi' : Installed x top count code val := fun i hi' =>
      ⟨(hf _ (by omega)).trans (hi i hi').1,(hf _ (by omega)).trans (hi i hi').2⟩
    obtain ⟨n,h₂,hn,hg⟩ := ih ((hf _ (by omega)).trans hsrc) hx
      ((hf _ (by omega)).trans hone) hi' hv (by omega)
    rw [show 158*(k+1)+3 = 154+(158*k+3)+4 by omega]
    exact ⟨n,.next (by omega) (by omega) h₁ h₂,hn,
      fun i hi => (hg _ hi).trans (hf _ (by omega))⟩

theorem load_run (h : Space s w top count W) (g : Good top count W code val)
    (hsrc : m 2 = (top : ℤ)) (hcnt : m 3 = (count : ℤ)) (hi : Installed m top count code val) :
    ∃ n, Run I l s w load m n (loadTime top count) ∧
      Written top count code val 0 n ∧ Fixed 4 top m n := by
  have hlo := h.low
  have hwords := h.words
  have hshort := h.short
  let z₁ := Ram.set m 28 1
  let z₂ := Ram.set z₁ 19 97
  let z₃ := Ram.set z₂ 20 (↑(top-97 : ℕ))
  have r₁ : Run I l s w (.atom (.const 28 1)) m z₁ 16 :=
    run_const (by omega) (by change 1 ≤ w; omega)
  have r₂ : Run I l s w (.atom (.const 19 97)) z₁ z₂ 16 :=
    run_const (by omega) (by change 97 ≤ w; omega)
  have r₃ : Run I l s w (.atom (.bin 20 .sub 2 19)) z₂ z₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₂,z₁,Ram.set,Op.eval,hsrc,Int.natCast_sub hlo]) (by rw [Int.natAbs_natCast]; omega)
  have hinit : Run I l s w (line [.const 28 1,.const 19 97,.bin 20 .sub 2 19]) m z₃ 52 :=
    .seq r₁ (.seq r₂ (.seq r₃ .skip))
  have hf : Fixed 4 top m z₃ := by
    intro i h
    exact (set_ne _ _ (by omega : i ≠ 20)).trans
      ((set_ne _ _ (by omega : i ≠ 19)).trans (set_ne _ _ (by omega : i ≠ 28)))
  have hb : Buffer s 97 (top-97) := by unfold Buffer; omega
  have h1 : z₃ 28 = 1 := by simp [z₃,z₂,z₁,Ram.set]
  obtain ⟨z₄,hclear,hzero,hg⟩ := wipe_run (I := I) (l := l) (m := z₃) (dst := 19)
    hb hshort ⟨.inr (by decide),by decide⟩ (by simp [z₃,z₂,Ram.set]) h1 (set_same _ _ _)
  have hf' : Fixed 4 top m z₄ := by
    apply hf.trans
    intro i h
    exact hg _ (by omega) (by unfold Outside; omega)
  let z₅ := Ram.set z₄ 4 (count : ℤ)
  have hcopy : Run I l s w (.atom (.copy 4 3)) z₄ z₅ 16 :=
    run_copy (by omega) (by omega) ((hf'.low (by decide : 3 < 4)).trans hcnt)
      (by rw [Int.natAbs_natCast]; omega)
  have hkeep := hf'.trans (show Fixed 4 top z₄ z₅ from Fixed.update _ _ le_rfl (by omega))
  have hone : z₅ 28 = 1 :=
    (set_ne _ _ (by decide : 28 ≠ 4)).trans
      ((hg.high (by decide : 16 ≤ 28) (.inl (by decide))).trans h1)
  have hwr : Written top count code val count z₅ := by
    intro i hi' hj
    have h₀ : z₅ i = 0 := by
      rw [show z₅ i = z₄ i from set_ne _ _ (by omega)]
      have hh := hzero (i-97) (by omega)
      rwa [show 97+(i-97) = i by omega] at hh
    rw [h₀,amount]
    symm
    exact Finset.sum_eq_zero (fun j _ => ite_eq_right (fun h => Nat.not_le.mpr j.isLt h.1))
  have hi' : Installed z₅ top count code val := fun i h =>
    ⟨(hkeep.high (by omega)).trans (hi i h).1,(hkeep.high (by omega)).trans (hi i h).2⟩
  obtain ⟨n,hr,hn,hframe⟩ := scatter_loop (I := I) (l := l) h g
    ((hkeep.low (by decide : 2 < 4)).trans hsrc) (set_same _ _ _) hone hi' hwr le_rfl
  have hrun := Run.seq hinit (Run.seq hclear (Run.seq hcopy hr))
  rw [show loadTime top count =
    52+((39+56*(top-97))+(16+(158*count+3)+1)+1)+1 by unfold loadTime; omega]
  exact ⟨n,hrun,hn,hkeep.trans hframe⟩

end Word3.Stream.Scatter
