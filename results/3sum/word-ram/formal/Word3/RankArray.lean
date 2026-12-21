import Word3.RankBounded

/-! A compiled scalar expression can be written successively into a disjoint
variable-length output segment. Capacity and word checks are part of Run. -/

namespace Word3.Rank.Scalar
open Word3.Ram
variable {A : Type} {C : Context A} {N : A → ℕ} {F : A → ℕ → ℕ}
variable {a r s s' w i c : ℕ} {m u I : Store}

theorem more_memory {t : ℕ} {p : Code} (h : Run I r s w p m u t) (hs : s ≤ s') :
    Run I r s' w p m u t := by
  induction h with
  | skip => exact .skip
  | atom h w =>
    apply Run.atom _ w
    rename_i _ instr
    cases instr <;> simp only [Instr.access] at * <;> omega
  | seq _ _ ih ih' => exact .seq ih ih'
  | test h _ ih => exact .test (h.trans_le hs) ih
  | stop h he => exact .stop (h.trans_le hs) he
  | next h he _ _ ih ih' => exact .next (h.trans_le hs) he ih ih'

namespace ArrayOut

abbrev Element (C : Context A) (N : A → ℕ) (F : A → ℕ → ℕ)
    (a : ℕ) (ha : C.lo ≤ a) :=
  Compiled (iterCtx C N (fun _ _ => 0) a ha) (fun y => F y.1 y.2.val) (a+5)

def body (a : ℕ) (f : Code) : Code :=
  .seq f
   (.seq (.atom (.store (a+3) (a+5)))
     (.seq (.atom (.bin (a+2) .add (a+2) (a+4)))
       (.seq (.atom (.bin (a+3) .add (a+3) (a+4)))
         (.atom (.bin (a+1) .sub (a+1) (a+4))))))

structure State (C : Context A) (x : A) (a c i z : ℕ) (m : Store) : Prop where
  ready : C.ready x m
  zero : m a = 0
  left : m (a+1) = ↑z
  idx : m (a+2) = ↑i
  ptr : m (a+3) = ↑(c+i)
  one : m (a+4) = 1

def Frame (c i n : ℕ) (m u : Store) : Prop :=
  ∀ j, c ≤ j → (j < c+i ∨ c+n ≤ j) → u j = m j

theorem body_run {ha : C.lo ≤ a} (step : Element C N F a ha)
    (x : A) (m I : Store) (r s w c i z : ℕ)
    (hstate : State C x a c i (z+1) m) (hN : i+(z+1) = N x)
    (hmem : a+5+step.span+1 ≤ c) (hspace : c+N x ≤ s) (hwide : s ≤ w)
    (ht : C.size x ^ step.exp ≤ w) (hv : ∀ j < N x, F x j ≤ w) :
    ∃ out t, Run I r s w (body a step.code) m out t ∧ t ≤ C.size x ^ step.exp + 68 ∧
      Preserved a m out ∧ State C x a c (i+1) z out ∧
      Frame c i (i+1) m out ∧ out (c+i) = ↑(F x i) := by
  let y : Points N := ⟨x,⟨i,by omega⟩⟩
  obtain ⟨u,t,hu,htu,hpr,hout⟩ := step.run y m I r c w
    ⟨hstate.ready,by simpa using hstate.zero,hstate.idx⟩ (by omega) ht
  change u (a+5) = ↑(F x i) at hout
  change t ≤ C.size x ^ step.exp at htu
  let m₁ := set u (c+i) (F x i)
  let m₂ := set m₁ (a+2) (↑(i+1) : ℤ)
  let m₃ := set m₂ (a+3) (↑(c+(i+1)) : ℤ)
  let m₄ := set m₃ (a+1) z
  have hp : u (a+3) = ↑(c+i) := (hpr _ (by omega)).trans hstate.ptr
  have hm : (u (a+3)).toNat = c+i := by rw [hp,Int.toNat_natCast]
  have r₁ : Run I r s w (.atom (.store (a+3) (a+5))) u m₁ 16 := by
    have hs := DotRam.atom_value (m := u) (s := s) (r := r) (w := w) (I := I)
      (i := .store (a+3) (a+5)) (z := ↑(F x i)) (by simp [Instr.access,hp];omega)
      hout (by rw [Int.natAbs_natCast];exact hv _ (by omega))
    simpa only [Instr.dest,hm] using hs
  have pre : Preserved (a+5) m m₁ := hpr.trans (Preserved.write _ (by omega) _)
  have hidx : m₁ (a+2) = ↑i := (pre _ (by omega)).trans hstate.idx
  have h1 : m₁ (a+4) = 1 := (pre _ (by omega)).trans hstate.one
  have r₂ : Run I r s w (.atom (.bin (a+2) .add (a+2) (a+4))) m₁ m₂ 16 :=
    DotRam.atom_value (i := .bin (a+2) .add (a+2) (a+4)) (z := ↑(i+1))
      (by simp [Instr.access];omega) (by rw [Instr.value,hidx,h1,Op.eval];simp)
      (by rw [Int.natAbs_natCast];omega)
  have hptr : m₂ (a+3) = ↑(c+i) :=
    (set_ne _ _ (by omega)).trans ((pre _ (by omega)).trans hstate.ptr)
  have h1' : m₂ (a+4) = 1 := (set_ne _ _ (by omega)).trans h1
  have r₃ : Run I r s w (.atom (.bin (a+3) .add (a+3) (a+4))) m₂ m₃ 16 :=
    DotRam.atom_value (i := .bin (a+3) .add (a+3) (a+4)) (z := ↑(c+(i+1)))
      (by simp [Instr.access];omega) (by rw [Instr.value,hptr,h1',Op.eval];omega)
      (by rw [Int.natAbs_natCast];omega)
  have hleft : m₃ (a+1) = ↑(z+1) := (set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans ((pre _ (by omega)).trans hstate.left))
  have h1'' : m₃ (a+4) = 1 := (set_ne _ _ (by omega)).trans h1'
  have r₄ : Run I r s w (.atom (.bin (a+1) .sub (a+1) (a+4))) m₃ m₄ 16 :=
    DotRam.atom_value (i := .bin (a+1) .sub (a+1) (a+4)) (z := ↑z)
      (by simp [Instr.access];omega) (by rw [Instr.value,hleft,h1'',Op.eval];omega)
      (by rw [Int.natAbs_natCast];omega)
  have pres : Preserved (a+1) m m₄ :=
    (((pre.down (by omega)).trans (Preserved.write _ (by omega) _)).trans
      (Preserved.write _ (by omega) _)).trans (Preserved.write _ le_rfl _)
  have high (j) (hj : c ≤ j) : m₄ j = m₁ j :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))
  refine ⟨_,_,.seq (more_memory hu (by omega)) (.seq r₁ (.seq r₂ (.seq r₃ r₄))),by omega,
    pres.down (by omega),?_,?_,?_⟩
  · exact ⟨C.after hstate.ready (by omega : C.lo ≤ a+1) pres,
      (pres _ (by omega)).trans hstate.zero,set_same _ _ _,
      (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_same _ _ _)),
      (set_ne _ _ (by omega)).trans (set_same _ _ _),(set_ne _ _ (by omega)).trans h1''⟩
  · intro j hj h
    exact (high j hj).trans ((set_ne _ _ (by omega)).trans (hu.outside hj))
  · exact (high _ (by omega)).trans (set_same _ _ _)

end ArrayOut
end Word3.Rank.Scalar
