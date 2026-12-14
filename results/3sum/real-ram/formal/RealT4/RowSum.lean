import RealT4.ZipCompiler

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine

theorem sum_abs (n b : ℕ) (f : ℕ → ℤ) (h : ∀ i < n, (f i).natAbs ≤ b) :
    (∑ i ∈ Finset.range n, f i).natAbs ≤ n*b := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (ih (fun i he => h i (by omega))) (h j (by omega)))

variable {I X Q : Type} [Fmt X] [Fmt Q] {C : Context I X}
  {n : I → ℕ} {ys : I → List Q}

def codeEach (C : Context I X) (n : I → ℕ) (f : Eval C n) :
    Context (Turns n) (X × ℕ) where
  data := fun p => (C.data p.val.1,p.val.2)
  level := fun p => C.level p.val.1
  vol := fun p => C.vol p.val.1
  w := C.w+1+f.k
  valid := fun p => ⟨input_mono (C.valid _) (words_mono _ (by omega)),
    p.property.le.trans (f.short _)⟩

def Eval.per {Y : Type} [Fmt Y] {y : I → Y} (f : Eval C y) (a : Eval C n) :
    Eval (codeEach C n a) (fun p => y p.val.1) :=
  f.reuse (D:=codeEach C n a) (fun p : Turns n => p.val.1) (codeEach C n a).use.left
    (fun _ => rfl) (fun _ => le_rfl)

def rowPartial (ys : I → List Q) (f : I → ℕ → Q → ℤ) (i : I) (j : ℕ) :=
  (ys i).map (fun x => ∑ t ∈ Finset.range j, f i t x)

def row_safe (f : I → ℕ → Q → ℤ) (a : Eval C n)
    (h : Eval (codeEach C n a)
      (fun p => (ys p.val.1).map (f p.val.1 p.val.2))) :
    StateOK C n (rowPartial ys f) where
  k := C.w+1+a.k+((codeEach C n a).w+1+h.k)
  safe := by
    intro i j hj
    apply (ok_list _).mpr
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    let b := words (C.level i) ((codeEach C n a).w+1+h.k)
    have bound : ∀ t < j, (f i t x).natAbs ≤ b := by
      intro t ht
      let p : Turns n := ⟨(i,t),ht.trans hj⟩
      have hb := h.safe p
      exact (ok_list _).mp hb (f i t x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    exact (sum_abs j b (fun t => f i t x) bound).trans
      (w_mul (hj.le.trans (a.short i)) (le_refl b))

def Eval.sumRows (a : Eval C n) (b : Tiny C n) (q : Eval C ys)
    (l : Budget C (fun i => (ys i).length)) (f : I → ℕ → Q → ℤ)
    (h : Eval (codeEach C n a)
      (fun p => (ys p.val.1).map (f p.val.1 p.val.2))) :
    Eval C (fun i => (ys i).map (fun x => ∑ t ∈ Finset.range (n i), f i t x)) := by
  let s := row_safe f a h
  let D := a.rounds s C.vol
  let init := q.map l (fun _ _ => (0:ℤ)) (q.items.int 0)
  refine a.repeatAll (rowPartial ys f) s (init.change ?_) b ?_
  · intro i; simp [rowPartial]
  · let ax := D.use.left.both D.use.right.left
    let each := h.reuse (D:=D) (fun p => p) ax (fun _ => rfl) (fun _ => le_rfl)
    let old := D.use.right.right
    let m := fun p : Turns n => ys p.val.1
    let p₀ := fun (p : Turns n) x => ∑ t ∈ Finset.range p.val.2, f p.val.1 t x
    let p₁ := fun (p : Turns n) => f p.val.1 p.val.2
    let z := Eval.iRow (C:=D) m p₀ p₁ old each ⟨l.k,fun p => l.le p.val.1⟩
    exact z.change (fun p => by simp [rowPartial,m,p₀,p₁,Finset.sum_range_succ])

end RealT4.Circuit
