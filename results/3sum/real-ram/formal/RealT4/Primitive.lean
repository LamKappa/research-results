import RealT4.Compiler

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine
variable {I J X Y Z : Type} [Fmt X] [Fmt Y] [Fmt Z]
  {C : Context I X} {y : I → Y} {z : I → Z}

def Eval.call (f : Eval C y) (p : Code Y Z) (k : ℕ) (z : I → Z)
    (hs : ∀ i, Runs (words (C.level i) k) p (y i) (z i) (bill (C.level i) (C.vol i) k)) :
    Eval C z := by
  refine ⟨.seq f.code p,f.k+k+3,fun i => ?_⟩
  exact .seq (f.atCap (by omega) i)
    ((hs i).widen (words_mono _ (by omega))) (b_more _ _ _ _ _)

def Eval.both (f : Eval C y) (g : Eval C z) : Eval C (fun i => (y i,z i)) := by
  refine ⟨.bind f.code (.bind (.seq (.gate L) g.code) (.gate (.pair (.snd L) R))),
    f.k+g.k+15,fun i => ?_⟩
  let a := bill (C.level i) (C.vol i) f.k
  let b := bill (C.level i) (C.vol i) g.k
  apply Runs.bind (y:=y i) (a:=a) (b:=b+12)
  · exact f.atCap (by omega) i
  · apply Runs.bind (y:=z i) (a:=b+3) (b:=8)
    · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2))
         (g.atCap (by omega) i) (by omega)
    · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
    · omega
  · exact le_trans (show a+(b+12)+1≤a+b+13 by omega) (b_more _ _ _ _ _)

def Eval.left {p : I → Y × Z} (f : Eval C p) : Eval C (fun i => (p i).1) :=
  f.thenGate L _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Eval.right {p : I → Y × Z} (f : Eval C p) : Eval C (fun i => (p i).2) :=
  f.thenGate R _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])

def Eval.pre {A : Context J X} (f : Eval C y) (q : J → I)
    (he : ∀ j, A.entry j=C.entry (q j)) (hv : ∀ j, C.vol (q j) ≤ A.vol j) :
    Eval A (fun j => y (q j)) := by
  refine ⟨f.code,f.k,fun j => ?_⟩
  have hm : A.level j = C.level (q j) := congrArg Prod.fst (he j)
  rw [he,hm]
  exact (f.cert _).relax (bill_vol _ _ (hv _))

def Eval.test {b : I → Bool} (f : Eval C b) (y : I → Y)
    (yes : Eval (C.over (fun j : {i // b i = true} => j.val)) (fun j => y j.val))
    (no : Eval (C.over (fun j : {i // b i = false} => j.val)) (fun j => y j.val)) : Eval C y := by
  let kp := yes.k+no.k
  let program : Code ((ℕ × X) × Bool) Y :=
    .branch R (.seq (.gate L) yes.code) (.seq (.gate L) no.code)
  refine ⟨.bind f.code program, f.k+kp+10,fun i => ?_⟩
  let a := bill (C.level i) (C.vol i) f.k
  let d := bill (C.level i) (C.vol i) kp
  apply Runs.bind (y:=b i) (a:=a) (b:=d+7)
  · exact f.atCap (by omega) i
  · apply Runs.branch (a:=d+3)
    · simp [Gate.safe]
    · cases he : b i with
      | true =>
        have hp := yes.atCap (show yes.k ≤ f.k+kp+10 by unfold kp;omega) ⟨i,he⟩
        exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2))
          (hp.relax (show bill (C.level i) (C.vol i) yes.k ≤ d from bill_mono _ _ (Nat.le_add_right _ _)))
          (by omega)
      | false =>
        have hp := no.atCap (show no.k ≤ f.k+kp+10 by unfold kp;omega) ⟨i,he⟩
        exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2))
          (hp.relax (show bill (C.level i) (C.vol i) no.k ≤ d from bill_mono _ _ (Nat.le_add_left _ _)))
          (by omega)
    · simp [Gate.size]
  · exact le_trans (show a+(d+7)+1 ≤ a+d+8 by omega) (b_more _ _ _ _ _)

def Eval.branch {b : I → Bool} (f : Eval C b) {z' : I → Y} (g : Eval C y) (k : Eval C z') :
    Eval C (fun i => if b i then y i else z' i) := by
  apply f.test
  · exact (g.over (fun j : {i // b i = true} => j.val)).change (by intro i; simp [i.property])
  · exact (k.over (fun j : {i // b i = false} => j.val)).change (by intro i; simp [i.property])

variable {a b : I → ℕ}

theorem Eval.short (f : Eval C a) (i : I) : a i ≤ words (C.level i) (C.w+1+f.k) := f.safe i

def Eval.arith (op : Arith) (f : Eval C a) (g : Eval C b) :
    Eval C (fun i => op.act (a i) (b i)) := by
  let k := C.w+1+f.k+(C.w+1+g.k)+1
  refine (f.both g).thenGate (.nat op L R) _ k (fun _ => rfl) ?_
  intro i
  simp only [Gate.safe,Gate.val,true_and]
  have le := (f.short i).trans (words_mono _ (show C.w+1+f.k ≤ k by unfold k;omega))
  cases op with
  | add => exact w_sum (f.short i) (g.short i)
  | mul => exact (w_mul (f.short i) (g.short i)).trans (words_mono _ (Nat.le_succ _))
  | sub => exact (Nat.sub_le _ _).trans le
  | div => exact (Nat.div_le_self _ _).trans le
  | mod => exact (Nat.mod_le _ _).trans le

def Eval.add (f : Eval C a) (g : Eval C b) : Eval C (fun i => a i+b i) := .arith .add f g
def Eval.sub (f : Eval C a) (g : Eval C b) : Eval C (fun i => a i-b i) := .arith .sub f g
def Eval.mul (f : Eval C a) (g : Eval C b) : Eval C (fun i => a i*b i) := .arith .mul f g
def Eval.div (f : Eval C a) (g : Eval C b) : Eval C (fun i => a i/b i) := .arith .div f g
def Eval.mod (f : Eval C a) (g : Eval C b) : Eval C (fun i => a i%b i) := .arith .mod f g
def Eval.diff (f : Eval C a) (g : Eval C b) : Eval C (fun i => (a i:ℤ)-b i) :=
  (f.both g).thenGate (.diff L R) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Eval.mag {a : I → ℤ} (f : Eval C a) : Eval C (fun i => (a i).natAbs) :=
  f.thenGate (.mag .arg) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Eval.neg {a : I → ℤ} (f : Eval C a) : Eval C (fun i => decide (a i < 0)) :=
  f.thenGate (.neg .arg) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Eval.lt (f : Eval C a) (g : Eval C b) : Eval C (fun i => decide (a i < b i)) :=
  (f.both g).thenGate (.ltn L R) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Eval.eq (f : Eval C a) (g : Eval C b) : Eval C (fun i => decide (a i = b i)) :=
  (f.both g).thenGate (.eqn L R) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])

variable {p q : I → ℝ}
def Eval.plus (f : Eval C p) (g : Eval C q) : Eval C (fun i => p i+q i) :=
  (f.both g).thenGate (.add L R) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Eval.minus (f : Eval C p) (g : Eval C q) : Eval C (fun i => p i-q i) :=
  (f.both g).thenGate (.sub L R) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Eval.less (f : Eval C p) (g : Eval C q) : Eval C (fun i => decide (p i < q i)) :=
  (f.both g).thenGate (.lt L R) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])

end RealT4.Circuit
