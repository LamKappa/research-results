import Word3.RankArray

namespace Word3.Rank.Scalar
open Word3.Ram
variable {A : Type} {C : Context A} {N : A → ℕ} {F : A → ℕ → ℕ} {a : ℕ}

namespace ArrayOut

theorem loop_run {ha : C.lo ≤ a} (step : Element C N F a ha)
    (x : A) (m I : Store) (r s w c i z : ℕ)
    (hstate : State C x a c i z m) (hN : i+z = N x)
    (hmem : a+5+step.span+1 ≤ c) (hspace : c+N x ≤ s) (hwide : s ≤ w)
    (ht : C.size x ^ step.exp ≤ w) (hv : ∀ j < N x, F x j ≤ w) :
    ∃ out t, Run I r s w (.loop (a+1) (body a step.code)) m out t ∧
      t ≤ z * (C.size x ^ step.exp+72)+3 ∧ Preserved a m out ∧
      out (a+3) = ↑(c+N x) ∧ Frame c i (N x) m out ∧ ∀ j, i ≤ j → j < N x → out (c+j) = ↑(F x j) := by
  induction z generalizing m i with
  | zero =>
    exact ⟨m,3,.stop (by omega) (by simpa using hstate.left),by simp,fun _ _ => rfl,by rw [← hN, Nat.add_zero];exact hstate.ptr,
      fun _ _ _ => rfl,fun j hj hj' => by omega⟩
  | succ z ih =>
    obtain ⟨u,t,hr,hc,hp,hu,hf,hval⟩ :=
      body_run step x m I r s w c i z hstate hN hmem hspace hwide ht hv
    obtain ⟨v,b,hr',hc',hp',hptr,hf',hval'⟩ := ih u (i+1) hu (by omega)
    refine ⟨_,_,.next (by omega) (by rw [hstate.left];omega) hr hr',?_,hp.trans hp',hptr,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro j hj h
      exact (hf' _ hj (by omega)).trans (hf _ hj (by omega))
    intro j hj hj'
    by_cases he : j = i
    · subst j
      exact (hf' _ (by omega) (Or.inl (by omega))).trans hval
    · exact hval' j (by omega) hj'

theorem price {B Z E U : ℕ} (hB : 2 ≤ B) (hZ : Z ≤ B^U) (hE : E ≤ B^U) :
    B^U + Z*(E+72) + 72 ≤ B^(U*2+8) := by
  rw [pow_add,pow_mul,sq]
  have hpos := power_one hB U
  have hprod := Nat.mul_le_mul hZ (Nat.add_le_add_right hE 72)
  rw [Nat.mul_add (B^U)] at hprod
  have h₁ := Nat.mul_le_mul_right (B^U) hpos
  have h₂ := Nat.mul_le_mul_left (B^U*B^U) (power_256 hB)
  rw [Nat.one_mul] at h₁
  omega

def code (a c : ℕ) (count step : Code) : Code :=
  .seq count
   (.seq (.atom (.const a 0))
    (.seq (.atom (.const (a+2) 0))
      (.seq (.atom (.const (a+3) c))
        (.seq (.atom (.const (a+4) 1))
          (.loop (a+1) (body a step))))))

end ArrayOut

structure Writer (C : Context A) (N : A → ℕ) (F : A → ℕ → ℕ) (a : ℕ) where
  code : Code
  dest : ℕ
  exp : ℕ
  run : ∀ x m I r s w, C.ready x m → dest+N x ≤ s → s ≤ w → C.size x ^ exp ≤ w →
    ∃ out t, Run I r s w code m out t ∧ t ≤ C.size x ^ exp ∧ Preserved a m out ∧
      out (a+3) = ↑(dest+N x) ∧ (∀ j < N x, out (dest+j) = ↑(F x j)) ∧ ∀ j, dest+N x ≤ j → out j = m j

def writeArray (n : Calc C N) (F : A → ℕ → ℕ) (a : ℕ) (ha : C.lo ≤ a)
    (f : Calc (iterCtx C N (fun _ _ => 0) a ha) (fun y => F y.1 y.2.val)) :
    Writer C N F a :=
  let M := n.build (a+1) (by omega)
  let J := f.build (a+5) (by change a+4 ≤ a+5; omega)
  let c := a+M.span+J.span+6
  let U := max (max M.exp J.exp) (max n.word f.word)
  {code := ArrayOut.code a c M.code J.code
   dest := c
   exp := U*2+8
   run := fun x m I r s w hm hmem hs hw => by
     have hc : a+5+J.span+1 ≤ c := by unfold c;omega
     have hspace : a+1+M.span ≤ c := by unfold c;omega
     have hB := C.two x
     have hU := power_mono hB (show U ≤ U*2+8 by omega)
     have h₁ := power_mono hB (show M.exp ≤ U by unfold U;omega)
     have h₂ := power_mono hB (show J.exp ≤ U by unfold U;omega)
     have h₃ := power_mono hB (show f.word ≤ U by unfold U;omega)
     have hn := (n.bound x).trans (power_mono hB (show n.word ≤ U by unfold U;omega))
     have hv (j) (hj : j < N x) : F x j ≤ w :=
       (f.bound ⟨x,⟨j,hj⟩⟩).trans (h₃.trans (hU.trans hw))
     obtain ⟨u,t₀,r₀,c₀,p₀,g₀⟩ := M.run x m I r c w hm hspace (by omega)
     let m1 := set u a 0
     let m2 := set m1 (a+2) 0
     let m3 := set m2 (a+3) c
     let m4 := set m3 (a+4) 1
     have r₁ : Run I r c w (.atom (.const a 0)) u m1 16 :=
       DotRam.atom_value (i := .const a 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
     have r₂ : Run I r c w (.atom (.const (a+2) 0)) m1 m2 16 :=
       DotRam.atom_value (i := .const (a+2) 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
     have r₃ : Run I r c w (.atom (.const (a+3) c)) m2 m3 16 :=
       DotRam.atom_value (i := .const (a+3) c) (z := ↑c) (by simp [Instr.access];omega) rfl
         (by rw [Int.natAbs_natCast];omega)
     have r₄ : Run I r c w (.atom (.const (a+4) 1)) m3 m4 16 :=
       DotRam.atom_value (i := .const (a+4) 1) (z := 1) (by simp [Instr.access];omega) rfl
         (by simp;omega)
     have pres : Preserved a m m4 :=
       ((((p₀.down (by omega)).trans (Preserved.write _ le_rfl _)).trans
         (Preserved.write _ (by omega) _)).trans (Preserved.write _ (by omega) _)).trans
         (Preserved.write _ (by omega) _)
     have state : ArrayOut.State C x a c 0 (N x) m4 := by
       refine ⟨C.after hm ha pres,?_,?_,?_,?_,?_⟩ <;>
         simp [m4,m3,m2,m1,Ram.set,g₀]
     obtain ⟨out,t,r₅,h₅,p₅,hptr,hf,hvals⟩ := ArrayOut.loop_run J x m4 I r s w c 0 (N x)
       state (Nat.zero_add _) hc hmem hs (by omega) hv
     have hcost := ArrayOut.price hB hn h₂
     have le : c ≤ s := by omega
     refine ⟨_,_,.seq (more_memory r₀ le) (.seq (more_memory r₁ le) (.seq (more_memory r₂ le)
       (.seq (more_memory r₃ le) (.seq (more_memory r₄ le) r₅)))),by omega,
       pres.trans p₅,hptr,fun j hj => hvals j (by omega) hj,?_⟩
     intro j hj
     have h : c ≤ j := by omega
     exact (hf j h (Or.inr hj)).trans ((r₄.outside h).trans ((r₃.outside h).trans
       ((r₂.outside h).trans ((r₁.outside h).trans (r₀.outside h)))))}

end Word3.Rank.Scalar
