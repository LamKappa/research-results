import Word3.RankRawTape

/-! A single run over all three original spans. Positions are kept in order,
including duplicate entries. The input-side carry word is replaced by the
exact number of stored records after it has been read. -/

namespace Word3.Rank.Raw
open Word3.Ram Word3.Carry DotRam BatchRam
variable {x : Instance} {p b d n κ h q D s w : ℕ} [hp : Fact p.Prime] {m : Store}

theorem prepare_run (hx : Admissible x n κ h) (pat : Pattern d)
    (hb : 2 ≤ b) (hprime : 4*b < p) (hpw : p ≤ w) (hmass : 4*n^κ ≤ w)
    (hbits : bits pat ≤ w) (hr : inputWords n ≤ w) (hw : s ≤ w)
    (hq : 17 ≤ q) (hptr : q < D) (hs : D+1+total x*(d+1) ≤ s)
    (md : m 0 = ↑(d+1)) (mp : m q = D) (mq : m D = ↑(bits pat)) :
    ∃ out, Run (x.tape n) (inputWords n) s w (prepare p b κ q) m out
      (readTicks κ (d+1) (total x)) ∧
      out 0 = ↑(d+1) ∧ out D = total x ∧
      MatrixData out (D+1) (allVectors p b (n^κ) x pat) ∧
      ∀ j, 17 ≤ j → (j < D ∨ D+1+total x*(d+1) ≤ j) → out j = m j := by
  let I := x.tape n
  let r := inputWords n
  let a₀ := D+1
  let a₁ := a₀+x.a*(d+1)
  let a₂ := a₁+x.b*(d+1)
  let a₃ := a₂+x.c*(d+1)
  have hend : a₃ = D+1+total x*(d+1) := by unfold a₃ a₂ a₁ a₀ total;ring
  have hm : 17 ≤ s := by omega
  have hI : r = 4+5*n := rfl
  have hL := hx.lengthA
  have hR := hx.lengthB
  have hT := hx.lengthC
  have h0 : 17 ≤ a₀ := by unfold a₀;omega
  have h01 : a₀ ≤ a₁ := Nat.le_add_right _ _
  have h12 : a₁ ≤ a₂ := Nat.le_add_right _ _
  have h23 : a₂ ≤ a₃ := Nat.le_add_right _ _
  have hr' : r ≤ w := hr
  obtain ⟨u,r₀,hu₁,hu₂,hu₀,fu⟩ := setShift_run (r := r) (κ := κ) I hm
    (by omega) (by omega : 1 ≤ w) (n := n) (by omega) rfl (by omega) m
  let v := set u 1 (↑(2*n) : ℤ)
  have r₁ : Run I r s w (.atom (.bin 1 .add 1 1)) u v 16 :=
    atom_value (i := .bin 1 .add 1 1) (z := ↑(2*n)) (by simp [Instr.access];omega)
      (by rw [Instr.value,hu₁,Op.eval];omega) (by rw [Int.natAbs_natCast];omega)
  have fv : Same m v := fu.put _ (by decide) _
  obtain ⟨uA,r₂,stA,hA₁,fA⟩ := startA_run (n := x.a) (κ := n^κ) (b := b) (d := d+1) (m := v)
    I r s w hw hq hptr (by omega) rfl (by omega) (by omega) (by omega)
    ((set_ne _ _ (by decide)).trans (hu₀.trans md))
    ((set_ne _ _ (by decide)).trans hu₂) ((fv _ hq).trans mp)
  have va (i : Fin x.a) : (I (4+i.val)).natAbs ≤ n^κ := by
    unfold I
    rw [tape_A hx]
    exact hx.valuesA _
  obtain ⟨vA,r₃,gA,tA,rA⟩ := segment_run I hw hr' hpw hb hprime (by omega) (by omega)
    h0 (show a₁ ≤ s by omega) (by omega) stA va
  have h1A : vA 1 = ↑(2*n) := (tA 1 (by decide) (Or.inl (by omega))).trans
    (hA₁.trans (set_same _ _ _))
  obtain ⟨uB,r₄,stB,hB₁,fB⟩ := reset_run (o := 2) (L := x.b) (I := I)
    hm hw hr' h1A (by omega) (by omega) rfl (by omega) gA
  have vb (i : Fin x.b) : (I (4+2*n+i.val)).natAbs ≤ n^κ := by
    unfold I
    rw [tape_B hx]
    exact hx.valuesB _
  obtain ⟨vB,r₅,gB,tB,rB⟩ := segment_run I hw hr' hpw hb hprime (by omega) (by omega)
    (show 17 ≤ a₁ by omega) (show a₂ ≤ s by omega) (by omega) stB vb
  have h1B : vB 1 = ↑(2*n) := (tB 1 (by decide) (Or.inl (by omega))).trans hB₁
  have fpre (j) (hj : 17 ≤ j) (hu : j < a₀ ∨ a₂ ≤ j) : vB j = m j := by
    have heA : j < a₀ ∨ a₁ ≤ j := by omega
    have heB : j < a₁ ∨ a₂ ≤ j := by omega
    exact (tB _ (by omega) heB).trans ((fB _ hj).trans
      ((tA _ (by omega) heA).trans ((fA _ hj).trans (fv _ hj))))
  obtain ⟨uC,r₆,stC,_,fC⟩ := startC_run (I := I) (L := x.c) hm hw hr' h1B
    (by omega) (by omega) rfl (by omega) (by omega) hq hptr (by omega)
    ((fpre _ hq (Or.inl (show q < D+1 by omega))).trans mp)
    ((fpre _ (by omega : 17 ≤ D) (Or.inl (Nat.lt_succ_self _))).trans mq) hbits gB
  have vc (i : Fin x.c) : (I (4+2*n+2*n+i.val)).natAbs ≤ 2*n^κ := by
    unfold I
    rw [tape_C hx]
    have := hx.valuesC i
    omega
  obtain ⟨vC,r₇,gC,tC,rC⟩ := segment_run I hw hr' hpw hb hprime (by omega) hbits
    (show 17 ≤ a₂ by omega) (show a₃ ≤ s by omega) (by omega) stC vc
  have hq' : vC q = D := (tC _ (by omega) (Or.inl (show q < a₂ by unfold a₀ at *;omega))).trans
    ((fC _ hq).trans ((fpre _ hq (Or.inl (show q < D+1 by omega))).trans mp))
  change State vC (d+1) (2*n^κ) (bits pat) b _ _ a₃ at gC
  rw [hend] at gC
  obtain ⟨out,r₈,hcnt,hout,final⟩ := storeCount_run I r hw hq hptr hs (Nat.succ_pos _) hq' gC
  have run := Run.seq r₀ <| Run.seq r₁ <| Run.seq r₂ <| Run.seq r₃ <| Run.seq r₄ <|
    Run.seq r₅ <| Run.seq r₆ <| Run.seq r₇ r₈
  refine ⟨out,?_,hout,hcnt,?_,?_⟩
  · have hc : readTicks κ (d+1) (total x) =
        κ*17+52+(16+(135+(x.a*((d+1)*224+126)+3+
          (67+(x.b*((d+1)*224+126)+3+(118+
          (x.c*((d+1)*224+126)+3+67+1)+1)+1)+1)+1)+1)+1)+1 := by
      unfold total readTicks
      ring
    rw [hc]
    exact run
  · have hDa : MatrixData out a₀ (fun i : Fin x.a =>
        rawVector p (d+1) b (shifted (n^κ) (I (4+i.val))) 0) := by
      apply move_matrix rA
      intro j hj hj'
      have h₀ : 17 ≤ j := by omega
      have u : j < a₁ := hj'
      exact (final _ h₀ (by unfold a₀ at hj;omega)).trans
        ((tC _ (by omega) (Or.inl (show j < a₂ by omega))).trans
          ((fC _ h₀).trans ((tB _ (by omega) (Or.inl u)).trans (fB _ h₀))))
    have hDb : MatrixData out a₁ (fun i : Fin x.b =>
        rawVector p (d+1) b (shifted (n^κ) (I (4+2*n+i.val))) 0) := by
      apply move_matrix rB
      intro j hj hj'
      have h₀ : 17 ≤ j := by omega
      exact (final _ h₀ (by unfold a₀ at h01;omega)).trans
        ((tC _ (by omega) (Or.inl hj')).trans (fC _ h₀))
    have hDc : MatrixData out a₂ (fun i : Fin x.c =>
        rawVector p (d+1) b (shifted (2*n^κ) (I (4+2*n+2*n+i.val))) (bits pat)) := by
      apply move_matrix rC
      intro j hj _
      exact final _ (by omega) (by unfold a₀ at h01;omega)
    unfold I at hDa hDb hDc
    simp_rw [tape_A hx,source_vector] at hDa
    simp_rw [tape_B hx,source_vector] at hDb
    simp_rw [tape_C hx,target_vector] at hDc
    have h2 : a₂ = a₀ + (x.a+x.b)*(d+1) := by unfold a₂ a₁;ring
    rw [h2] at hDc
    exact matrix_append (matrix_append hDa hDb) hDc
  · intro j hj h
    have he : j < a₀ ∨ a₃ ≤ j := by unfold a₀;omega
    exact (final _ hj (by omega)).trans ((tC _ (by omega)
      (show j < a₂ ∨ a₃ ≤ j by omega)).trans ((fC _ hj).trans (fpre _ hj (by omega))))

end Word3.Rank.Raw
