import RealT4.Rates

/-! A constructive calculus of uniform compilers. Index and output families
occur only in correctness proofs. The generated code sees exactly (h,input).
In particular, no access to the index, predicates defining the family or
the resource function is added by passing to a subtype. -/
noncomputable section
namespace RealT4.Circuit
open RealT4.Machine

theorem small_mono {x : Data} {m n : ℕ} (hw : x.small m) (he : m ≤ n) : x.small n := by
  induction x with
  | nat _ | int _ => exact le_trans hw he
  | real | flag | nil => trivial
  | pair _ _ i j => exact ⟨i hw.1,j hw.2⟩
  | leaf _ ih => exact ih hw

theorem input_mono [Fmt X] {x : X} {m n : ℕ} (hw : InputOK m x) (he : m ≤ n) :
    InputOK n x := small_mono hw he

structure Context (I X : Type) [Fmt X] where
  level : I → ℕ
  vol : I → ℕ
  data : I → X
  w : ℕ
  valid : ∀ i, InputOK (words (level i) w) (data i)

variable {I J X Y Z : Type} [Fmt X] [Fmt Y] [Fmt Z]

def Context.entry (C : Context I X) (i : I) := (C.level i,C.data i)

theorem Context.ok (C : Context I X) (i : I) :
    InputOK (words (C.level i) (C.w+1)) (C.entry i) := by
  exact ⟨(Nat.le_succ _).trans ((h_word _).trans (words_mono _ (Nat.le_add_left _ _))),
    input_mono (C.valid _) (words_mono _ (Nat.le_succ _))⟩

def Context.over (C : Context I X) (f : J → I) : Context J X :=
  ⟨C.level ∘ f,C.vol ∘ f,C.data ∘ f,C.w,fun j => C.valid (f j)⟩

def Context.rebill (C : Context I X) (r : I → ℕ) : Context I X :=
  ⟨C.level,r,C.data,C.w,C.valid⟩
def Context.unit (C : Context I X) := C.rebill (fun _ => 0)

/-- A compiler returns the finite program and a fixed exponent together with
a universal time and output guarantee. -/
structure Eval (C : Context I X) (y : I → Y) where
  code : Code (ℕ × X) Y
  k : ℕ
  cert : ∀ i, Runs (words (C.level i) k) code (C.entry i) (y i)
    (bill (C.level i) (C.vol i) k)

variable {C : Context I X} {y : I → Y} {z : I → Z}

theorem Eval.atCap (f : Eval C y) {k : ℕ} (hk : f.k ≤ k) (i : I) :
    Runs (words (C.level i) k) f.code (C.entry i) (y i)
      (bill (C.level i) (C.vol i) f.k) :=
  (f.cert i).widen (words_mono _ hk)

theorem Eval.correct (f : Eval C y) (i : I) :
    run f.code (C.entry i) = y i := (f.cert i).exact

theorem Eval.safe (f : Eval C y) (i : I) :
    InputOK (words (C.level i) (C.w+1+f.k)) (y i) := by
  exact ((f.atCap (Nat.le_add_left _ (C.w+1)) i).storage_bound
    (input_mono (C.ok _) (words_mono _ (Nat.le_add_right _ _)))).2.1

def Eval.output (f : Eval C y) : Context I Y :=
  ⟨C.level,C.vol,y,C.w+1+f.k,f.safe⟩

def Eval.also (f : Eval C y) : Context I (X × Y) :=
  ⟨C.level,C.vol,fun i => (C.data i,y i),C.w+1+f.k,
    fun i => ⟨input_mono (C.valid _) (words_mono _ (by omega)), f.safe i⟩⟩

def Eval.change (f : Eval C y) {y' : I → Y} (e : ∀ i, y i=y' i) : Eval C y' :=
  ⟨f.code,f.k,fun i => by rw [← e i]; exact f.cert i⟩

def Eval.over (f : Eval C y) (q : J → I) : Eval (C.over q) (fun j => y (q j)) :=
  ⟨f.code,f.k,fun j => f.cert (q j)⟩

def Eval.raise (f : Eval C y) {r : I → ℕ} (e : ∀ i, C.vol i ≤ r i) :
    Eval (C.rebill r) y := ⟨f.code,f.k,fun i => (f.cert i).relax (bill_vol _ _ (e i))⟩

def Eval.free (f : Eval C.unit y) : Eval C y :=
  ⟨f.code,f.k,fun i => (f.cert i).relax (bill_vol _ _ (Nat.zero_le _))⟩

def Eval.ofGate (C : Context I X) (g : Gate (ℕ × X) Y) (y : I → Y)
    (k : ℕ) (e : ∀ i, g.val (C.entry i) = y i)
    (v : ∀ i, g.safe (words (C.level i) k) (C.entry i)) :
    Eval C y := by
  refine ⟨.gate g,k+g.size,fun i => .gate (e i) ?_ ?_⟩
  · exact Gate.mono (words_mono _ (Nat.le_add_right _ _)) (v i)
  · exact (Nat.le_add_left _ _).trans (bill_lt _ _ _).le

def Context.use (C : Context I X) : Eval C C.data :=
  .ofGate C R _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Context.h (C : Context I X) : Eval C C.level :=
  .ofGate C L _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Context.const (C : Context I X) (n : ℕ) : Eval C (fun _ => n) :=
  .ofGate C (.lit n) _ n (fun _ => rfl) (fun _ => (words_lt _ _).le)

def Eval.thenGate (f : Eval C y) (g : Gate Y Z) (z : I → Z) (k : ℕ)
    (e : ∀ i, g.val (y i) = z i)
    (v : ∀ i, g.safe (words (C.level i) k) (y i)) :
    Eval C z := by
  refine ⟨.seq f.code (.gate g),f.k+k+g.size+3,fun i => ?_⟩
  apply Runs.seq (y:=y i) (a:=bill (C.level i) (C.vol i) f.k) (b:=g.size)
  · exact f.atCap (by omega) _
  · exact .gate (e _) (Gate.mono (words_mono _ (by omega)) (v i)) le_rfl
  · have e' := b_sum (le_refl (bill (C.level i) (C.vol i) f.k))
      (bill_lt (C.level i) (C.vol i) (g.size+1)).le
    rw [Nat.add_assoc]
    exact e'.trans (bill_mono _ _ (by omega))

def Eval.thenDo (f : Eval C y) (g : Eval f.output z) : Eval C z := by
  refine ⟨.seq (.bind f.code (.gate (.pair (.fst L) R))) g.code, f.k+g.k+13,fun i => ?_⟩
  let a := bill (C.level i) (C.vol i) f.k
  let b := bill (C.level i) (C.vol i) g.k
  apply Runs.seq (y:=f.output.entry i) (a:=a+10) (b:=b)
  · apply Runs.bind (y:=y i) (a:=a) (b:=8)
    · exact f.atCap (by omega) _
    · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
    · omega
  · exact g.atCap (by omega) _
  · have h' := b_more (C.level i) (C.vol i) f.k g.k 11
    apply le_trans _ (bill_mono _ _ (show f.k+g.k+11+2 ≤ f.k+g.k+13 by omega))
    exact le_trans (by unfold a b;omega) h'

def Eval.extend (f : Eval C y) (g : Eval f.also z) : Eval C z := by
  refine ⟨.seq (.bind f.code (.gate (.pair (.fst L) (.pair (.snd L) R)))) g.code,
    f.k+g.k+16,fun i => ?_⟩
  let a := bill (C.level i) (C.vol i) f.k
  let b := bill (C.level i) (C.vol i) g.k
  apply Runs.seq (y:=f.also.entry i) (a:=a+12) (b:=b)
  · apply Runs.bind (y:=y i) (a:=a) (b:=11)
    · exact f.atCap (by omega) _
    · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
    · omega
  · exact g.atCap (by omega) _
  · have h' := b_more (C.level i) (C.vol i) f.k g.k 13
    apply le_trans _ (bill_mono _ _ (show f.k+g.k+13+2 ≤ f.k+g.k+16 by omega))
    exact le_trans (by unfold a b;omega) h'

end RealT4.Circuit
