import RealT4.Volume

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine
variable {I X Y Z : Type} [Fmt X] [Fmt Y] [Fmt Z]
  {C : Context I X} {xs : I → List Y} {a : I → Y}

def Context.nil (C : Context I X) (Y : Type) [Fmt Y] : Eval C (fun _ => ([] : List Y)) :=
  .ofGate C .nil _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Eval.cons (f : Eval C a) (g : Eval C xs) : Eval C (fun i => a i :: xs i) :=
  (f.both g).thenGate (.cons L R) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Eval.empty (f : Eval C xs) : Eval C (fun i => (xs i).isEmpty) :=
  f.thenGate (.isNil .arg) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Eval.headD (f : Eval C xs) (g : Eval C a) :
    Eval C (fun i => (xs i).headD (a i)) :=
  (f.both g).thenGate (.head L R) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])
def Eval.tail (f : Eval C xs) : Eval C (fun i => (xs i).tail) :=
  f.thenGate (.tail .arg) _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])

def Eval.rev (f : Eval C xs) (h : Budget C (fun i => (xs i).length)) :
    Eval C (fun i => (xs i).reverse) :=
  f.chip revP _ ((Budget.const C 8).add (h.times (Budget.const C.unit 12))) (Short.const C 1)
    (fun _ => rev_runs _)

def Eval.len (f : Eval C xs) (h : Budget C (fun i => (xs i).length)) (w : Short C C.vol) :
    Eval C (fun i => (xs i).length) :=
  let b := h.small w
  f.chip lengthP _ ((Budget.const C 8).add (h.times (Budget.const C.unit 10)))
    (m:=fun i => words (C.level i) b.k) ⟨b.k,fun _ => le_rfl⟩ (fun i => length_runs _ (b.le i))

def Eval.range {n : I → ℕ} (f : Eval C n) (h : Budget C n) : Eval C (fun i => List.range (n i)) :=
  f.chip rangeP _
    (((Budget.const C 15).add (h.times (Budget.const C.unit 22))).down
      (b:=fun i => 15+22*n i) (fun i => by simp [mul_comm]))
    f.bounded (fun _ => range_runs le_rfl)

abbrev Items {I Y : Type} (xs : I → List Y) := {p : I × Y // p.2 ∈ xs p.1}

def Eval.iterCtx (f : Eval C xs) (v : I → ℕ) : Context (Items xs) (X × Y) where
  level := fun p => C.level p.val.1
  vol := fun p => v p.val.1
  data := fun p => (C.data p.val.1,p.val.2)
  w := C.w+1+f.k
  valid := fun p => ⟨input_mono (C.valid p.val.1) (words_mono _ (by omega)),
      (ok_list _).mp (f.safe p.val.1) _ p.property⟩

def Eval.items (f : Eval C xs) := f.iterCtx (fun _ => 0)

def adapt {X Y Z : Type} [Fmt X] [Fmt Y] [Fmt Z] (p : Code (ℕ × X × Y) Z) :
    Code ((ℕ × X) × Y) Z :=
  .seq (.gate (.pair (.fst L) (.pair (.snd L) R))) p

private theorem iter_cost (h r a b m v k : ℕ) (hl : m*(v+1) ≤ bill h r k) :
    bill h r a + (20 + m*(bill h v b+13+32)) + 1 ≤ bill h r (a+k+b+75) := by
  have hb : bill h v b + 13 + 32 ≤ bill h v (b+46) := by
    have e := b_sum (le_refl (bill h v b)) (bill_lt h v 45).le
    omega
  have hm : m*(bill h v b+13+32) ≤ bill h r (k+(b+46)) := by
    apply le_trans (Nat.mul_le_mul_left _ hb)
    change m*((v+1)*slow h (b+46)) ≤ _
    rw [← mul_assoc]
    exact b_mul hl le_rfl
  have hs := b_sum (b_sum (le_refl (bill h r a)) hm) (bill_lt h r 21).le
  exact le_trans (by omega) (hs.trans (bill_mono _ _ (by omega)))

def Eval.mapWork (f : Eval C xs) (v : I → ℕ)
    (b : Budget C (fun i => (xs i).length*(v i+1))) (g : I → Y → Z)
    (body : Eval (f.iterCtx v) (fun p => g p.val.1 p.val.2)) :
    Eval C (fun i => (xs i).map (g i)) := by
  let k := f.k+b.k+body.k+75
  refine ⟨.bind f.code (mapP (adapt body.code)),k,fun i => ?_⟩
  let r := bill (C.level i) (v i) body.k
  apply Runs.bind (y:=xs i) (a:=bill (C.level i) (C.vol i) f.k)
    (b:=20+(xs i).length*(r+13+32))
  · exact f.atCap (by unfold k;omega) _
  · apply map_runs (f:=g i) (b:=r+13)
    intro x hx
    have h := body.atCap (show body.k ≤ k by unfold k;omega) ⟨(i,x),hx⟩
    apply Runs.seq (y:=(C.level i,C.data i,x)) (a:=12) (b:=r)
    · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
    · exact h
    · omega
  · exact iter_cost _ _ _ _ _ _ _ (b.le i)

def Eval.map (f : Eval C xs) (b : Budget C (fun i => (xs i).length))
    (g : I → Y → Z) (body : Eval f.items (fun p => g p.val.1 p.val.2)) :
    Eval C (fun i => (xs i).map (g i)) :=
  f.mapWork (fun _ => 0) (b.down (by intro; simp)) g body

end RealT4.Circuit
