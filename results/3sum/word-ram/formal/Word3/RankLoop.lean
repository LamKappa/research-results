import Word3.RankArithmetic

/-! A bounded, data-dependent loop. The current value, remaining iterations,
index and one occupy the first four temporary registers. All step expressions
use registers strictly after this window. -/

namespace Word3.Rank.Scalar
open Word3.Ram
variable {A : Type} {C : Context A} {N f : A → ℕ} {V : A → ℕ → ℕ}
variable {a e : ℕ}

abbrev Points (N : A → ℕ) := Σ x : A, Fin (N x)

def iterCtx (C : Context A) (N : A → ℕ) (V : A → ℕ → ℕ) (a : ℕ) (ha : C.lo ≤ a) :
    Context (Points N) where
  size p := C.size p.1
  two p := C.two p.1
  lo := a+4
  ready p m := C.ready p.1 m ∧ m a = ↑(V p.1 p.2.val) ∧ m (a+2) = ↑p.2.val
  move := by
    intro p m n hm he
    exact ⟨C.move hm.1 (fun i hi => he i (by omega)),(he a (by omega)).trans hm.2.1,
      (he (a+2) (by omega)).trans hm.2.2⟩

def Calc.under (c : Calc C f) (N : A → ℕ) (V : A → ℕ → ℕ) (a : ℕ) (ha : C.lo ≤ a) :
    Calc (iterCtx C N V a ha) (fun x => f x.1) :=
  c.pull Sigma.fst (fun _ => rfl) (by change C.lo ≤ a+4;omega) (fun _ _ h => h.1)

def Calc.index (n : Calc C N) (V : A → ℕ → ℕ) (a : ℕ) (ha : C.lo ≤ a) :
    Calc (iterCtx C N V a ha) (fun x => x.2.val) :=
  Calc.reg _ (a+2) n.word (by change a+2 < a+4;omega) (fun _ _ h => h.2.2)
    (fun x => x.2.isLt.le.trans (n.bound x.1))

def Calc.value (N : A → ℕ) (V : A → ℕ → ℕ) (a : ℕ) (ha : C.lo ≤ a)
    (e : ℕ) (hv : ∀ x i, i ≤ N x → V x i ≤ C.size x ^ e) :
    Calc (iterCtx C N V a ha) (fun x => V x.1 x.2.val) :=
  Calc.reg _ a e (by change a < a+4;omega) (fun _ _ h => h.2.1)
    (fun x => hv _ _ x.2.isLt.le)

def body (a : ℕ) (step : Code) : Code :=
  .seq step
    (.seq (.atom (.copy a (a+4)))
      (.seq (.atom (.bin (a+2) .add (a+2) (a+3)))
        (.atom (.bin (a+1) .sub (a+1) (a+3)))))

structure LoopState (C : Context A) (x : A) (V : A → ℕ → ℕ) (m : Store) (a i z : ℕ) : Prop where
  ready : C.ready x m
  val : m a = ↑(V x i)
  left : m (a+1) = ↑z
  idx : m (a+2) = ↑i
  one : m (a+3) = 1

abbrev StepCode (C : Context A) (N : A → ℕ) (V : A → ℕ → ℕ) (a : ℕ) (ha : C.lo ≤ a) :=
  Compiled (iterCtx C N V a ha) (fun y => V y.1 (y.2.val+1)) (a+4)

theorem iterStep {ha : C.lo ≤ a} (step : StepCode C N V a ha)
    (x : A) (m I : Store) (r s w i z : ℕ)
    (hstate : LoopState C x V m a i (z+1)) (hN : i+(z+1) = N x)
    (hmem : a+4+step.span + 1 ≤ s) (ht : C.size x ^ step.exp ≤ w)
    (hn : N x ≤ w) (hv : ∀ j, j ≤ N x → V x j ≤ w) :
    ∃ out t, Run I r s w (body a step.code) m out t ∧ t ≤ C.size x ^ step.exp + 51 ∧
      Preserved a m out ∧ LoopState C x V out a (i+1) z := by
  let y : Points N := ⟨x,⟨i,by omega⟩⟩
  obtain ⟨u,t,hu,htu,hpr,hout⟩ := step.run y m I r s w
    ⟨hstate.ready,hstate.val,hstate.idx⟩ (by omega) ht
  change u (a+4) = ↑(V x (i+1)) at hout
  change t ≤ C.size x ^ step.exp at htu
  let m₁ := set u a (V x (i+1))
  let m₂ := set m₁ (a+2) (↑(i+1) : ℤ)
  let m₃ := set m₂ (a+1) z
  have run₁ : Run I r s w (.atom (.copy a (a+4))) u m₁ 16 :=
    DotRam.atom_value (i := .copy a (a+4)) (z := ↑(V x (i+1))) (by simp [Instr.access];omega)
      hout (by rw [Int.natAbs_natCast];exact hv _ (by omega))
  have hidx : m₁ (a+2) = ↑i := (set_ne _ _ (by omega)).trans
    ((hpr _ (by omega)).trans hstate.idx)
  have h1 : m₁ (a+3) = 1 := (set_ne _ _ (by omega)).trans
    ((hpr _ (by omega)).trans hstate.one)
  have run₂ : Run I r s w (.atom (.bin (a+2) .add (a+2) (a+3))) m₁ m₂ 16 :=
    DotRam.atom_value (i := .bin (a+2) .add (a+2) (a+3)) (z := ↑(i+1))
      (by simp [Instr.access];omega) (by rw [Instr.value,hidx,h1,Op.eval];simp)
      (by rw [Int.natAbs_natCast];omega)
  have hleft : m₂ (a+1) = ↑(z+1) := (set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans ((hpr _ (by omega)).trans hstate.left))
  have h1' : m₂ (a+3) = 1 := (set_ne _ _ (by omega)).trans h1
  have run₃ : Run I r s w (.atom (.bin (a+1) .sub (a+1) (a+3))) m₂ m₃ 16 :=
    DotRam.atom_value (i := .bin (a+1) .sub (a+1) (a+3)) (z := ↑z)
      (by simp [Instr.access];omega) (by rw [Instr.value,hleft,h1',Op.eval];simp)
      (by rw [Int.natAbs_natCast];omega)
  have hpres : Preserved a m m₃ :=
    (((hpr.down (by omega)).trans (Preserved.write _ le_rfl _)).trans
      (Preserved.write _ (by omega) _)).trans (Preserved.write _ (by omega) _)
  refine ⟨_,_,.seq hu (.seq run₁ (.seq run₂ run₃)),by omega,hpres,?_,?_,?_,?_,?_⟩
  · exact C.after hstate.ready ha hpres
  · exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_same _ _ _))
  · exact set_same _ _ _
  · exact (set_ne _ _ (by omega)).trans (set_same _ _ _)
  · exact (set_ne _ _ (by omega)).trans h1'


theorem iterRun {ha : C.lo ≤ a} (step : StepCode C N V a ha)
    (x : A) (m I : Store) (r s w i z : ℕ)
    (hstate : LoopState C x V m a i z) (hN : i+z = N x)
    (hmem : a+4+step.span+1 ≤ s) (ht : C.size x ^ step.exp ≤ w)
    (hn : N x ≤ w) (hv : ∀ j, j ≤ N x → V x j ≤ w) :
    ∃ out t, Run I r s w (.loop (a+1) (body a step.code)) m out t ∧
      t ≤ z * (C.size x ^ step.exp+55) + 3 ∧
      Preserved a m out ∧ out a = ↑(V x (N x)) := by
  induction z generalizing i m with
  | zero =>
    refine ⟨m,3,.stop (by omega) (by simpa using hstate.left),by simp,fun _ _ => rfl,?_⟩
    rw [← hN,Nat.add_zero]
    exact hstate.val
  | succ z ih =>
    obtain ⟨u,t,h1,hc,hp,hu⟩ := iterStep step x m I r s w i z hstate hN hmem ht hn hv
    obtain ⟨v,b,h2,hb,he,hv'⟩ := ih u (i+1) hu (by omega)
    refine ⟨_,_,.next (by omega) (by rw [hstate.left];omega) h1 h2,?_,hp.trans he,hv'⟩
    rw [Nat.succ_mul]
    omega

theorem loop_price {B Z E U : ℕ} (hB : 2 ≤ B) (hZ : Z ≤ B^U) (hE : E ≤ B^U) :
    B^U + B^U + Z*(E+55) + 39 ≤ B^(U*2+8) := by
  rw [pow_add,pow_mul,sq]
  have hpos := power_one hB U
  have hprod := Nat.mul_le_mul hZ (Nat.add_le_add_right hE 55)
  rw [Nat.mul_add (B^U)] at hprod
  have h₁ := Nat.mul_le_mul_right (B^U) hpos
  have h₂ := Nat.mul_le_mul_left (B^U*B^U) (power_256 hB)
  rw [Nat.one_mul] at h₁
  omega


def foldCode (a : ℕ) (seed count step : Code) : Code :=
  .seq seed (.seq count (.seq (.atom (.const (a+2) 0))
    (.seq (.atom (.const (a+3) 1)) (.loop (a+1) (body a step)))))

def Calc.fold (n : Calc C N) (V : A → ℕ → ℕ) (e : ℕ)
    (hv : ∀ x j, j ≤ N x → V x j ≤ C.size x ^ e)
    (seed : Calc C (fun x => V x 0))
    (step : ∀ a (ha : C.lo ≤ a), Calc (iterCtx C N V a ha)
      (fun y => V y.1 (y.2.val+1))) :
    Calc C (fun x => V x (N x)) where
  word := e
  bound x := hv x _ le_rfl
  build a ha :=
    let A₀ := seed.build a ha
    let N₀ := n.build (a+1) (by omega)
    let F := (step a ha).build (a+4) le_rfl
    let U := max (max A₀.exp N₀.exp) (max F.exp (max e n.word))
    {code := foldCode a A₀.code N₀.code F.code
     span := A₀.span + N₀.span + F.span + 5
     exp := U*2+8
     run := fun x m I r s w hm hs hw => by
       have hB := C.two x
       have hU := power_mono hB (show U ≤ U*2+8 by omega)
       have h₁ := power_mono hB (show A₀.exp ≤ U by unfold U;omega)
       have h₂ := power_mono hB (show N₀.exp ≤ U by unfold U;omega)
       have h₃ := power_mono hB (show F.exp ≤ U by unfold U;omega)
       have h₄ := power_mono hB (show e ≤ U by unfold U;omega)
       have hn := (n.bound x).trans (power_mono hB (show n.word ≤ U by unfold U;omega))
       have hx := power_one hB U
       obtain ⟨u,t₁,r₁,c₁,p₁,g₁⟩ := A₀.run x m I r s w hm (by omega) (by omega)
       obtain ⟨v,t₂,r₂,c₂,p₂,g₂⟩ := N₀.run x u I r s w (C.after hm ha p₁) (by omega) (by omega)
       let st₁ := set v (a+2) 0
       let st₂ := set st₁ (a+3) 1
       have r₃ : Run I r s w (.atom (.const (a+2) 0)) v st₁ 16 :=
         DotRam.atom_value (i := .const (a+2) 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
       have r₄ : Run I r s w (.atom (.const (a+3) 1)) st₁ st₂ 16 :=
         DotRam.atom_value (i := .const (a+3) 1) (z := 1) (by simp [Instr.access];omega) rfl
           (by simp;omega)
       have hpre : Preserved a m st₂ :=
         ((p₁.trans (p₂.down (by omega))).trans (Preserved.write _ (by omega) _)).trans
           (Preserved.write _ (by omega) _)
       have hstate : LoopState C x V st₂ a 0 (N x) := by
         refine ⟨C.after hm ha hpre,?_,?_,?_,?_⟩
         · exact (set_ne _ _ (by omega)).trans
             ((set_ne _ _ (by omega)).trans ((p₂ _ (by omega)).trans g₁))
         · exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans g₂)
         · exact (set_ne _ _ (by omega)).trans (set_same _ _ _)
         · exact set_same _ _ _
       have hv' : ∀ j, j ≤ N x → V x j ≤ w := fun j hj =>
         (hv x j hj).trans (h₄.trans (hU.trans hw))
       obtain ⟨out,t,r₅,h₅,p₅,g₅⟩ := iterRun F x st₂ I r s w 0 (N x)
         hstate (Nat.zero_add _) (by omega) (by omega) (by omega) hv'
       have hcost := loop_price hB hn h₃
       exact ⟨_,_,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ r₅))),by omega,hpre.trans p₅,g₅⟩}

end Word3.Rank.Scalar
