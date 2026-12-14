import RealT4.SignedWords

namespace RealT4.Machine
variable {X Y : Type} [Fmt X] [Fmt Y] {M : ℕ}

abbrev Zipped (X Y : Type) := List Y × List (X × Y)

def zipStep : Code (Y × X × Zipped X Y) (Zipped X Y) :=
  .gate (.pair (.tail (.fst (.snd R)))
    (.cons (.pair (.fst R) (.head (.fst (.snd R)) L)) (.snd (.snd R))))
def zipP : Code (Y × List X × List Y) (List (X × Y)) :=
  .seq (.seq (.gate (.pair L (.pair (.fst R) (.pair (.snd R) .nil))))
     (.scan zipStep)) (.seq (.gate R) revP)

theorem zip_scan (d : Y) (xs : List X) (ys : List Y) (acc : List (X × Y))
    (h : xs.length=ys.length) :
    Runs M (.scan zipStep) (d,xs,ys,acc) ([],(xs.zip ys).reverse++acc) (1+40*xs.length) := by
  induction xs generalizing ys acc with
  | nil =>
    have he : ys=[] := List.length_eq_zero_iff.mp h.symm
    subst ys
    exact .scanNil le_rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      have he : xs.length = ys.length := by simpa using h
      exact .scanCons (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 35))
        (ih ys ((x,y)::acc) he) (by simp only [List.length_cons];omega)

theorem zip_runs (d : Y) (xs : List X) (ys : List Y) (h : xs.length = ys.length) :
    Runs M zipP (d,xs,ys) (xs.zip ys) (45+55*xs.length) := by
  have hs := zip_scan (M:=M) d xs ys [] h
  rw [List.append_nil] at hs
  have hr := rev_runs (M:=M) (xs.zip ys).reverse
  rw [List.reverse_reverse,List.length_reverse,List.length_zip,←h,min_self] at hr
  apply Runs.seq (y:=([],(xs.zip ys).reverse)) (a:=25+40*xs.length) (b:=14+xs.length*12)
  · exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 20)) hs (by omega)
  · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2)) hr (by omega)
  · omega

end RealT4.Machine

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine

variable {I X Y Z : Type} [Fmt X] [Fmt Y] [Fmt Z] {C : Context I X}
  {xs : I → List Y} {ys : I → List Z} {d : I → Z}

def Eval.zip (f : Eval C xs) (g : Eval C ys) (defaultZ : Eval C d)
    (len : Budget C (fun i => (xs i).length)) (e : ∀ i, (xs i).length=(ys i).length) :
    Eval C (fun i => (xs i).zip (ys i)) :=
  (defaultZ.both (f.both g)).chip zipP _
    (((Budget.const C 45).add (len.times (Budget.const C.unit 55))).down
      (b:=fun i => 45+55*(xs i).length) (fun _ => by omega))
    (Short.const C 0) (fun i => zip_runs _ _ _ (e i))

omit [Fmt Y] [Fmt Z] in
theorem zip_maps {A : Type} (l : List A) (f : A → Y) (g : A → Z) :
    (l.map f).zip (l.map g) = l.map (fun x => (f x,g x)) := by
  induction l <;> simp_all

def Eval.zipRows {A : Type} {l : I → List A} {a : I → A → Y} {b : I → A → Z}
    (p : Eval C (fun i => (l i).map (a i))) (q : Eval C (fun i => (l i).map (b i)))
    (defaultZ : Eval C d) (len : Budget C (fun i => (l i).length)) :
    Eval C (fun i => (l i).map (fun x => (a i x,b i x))) :=
  (p.zip q defaultZ (len.down (by simp)) (by simp)).change (fun i => zip_maps (l i) _ _)

def Eval.iRow {A : Type} (l : I → List A) (p q : I → A → ℤ)
    (f : Eval C (fun i => (l i).map (p i))) (g : Eval C (fun i => (l i).map (q i)))
    (len : Budget C (fun i => (l i).length)) :
    Eval C (fun i => (l i).map (fun x => p i x + q i x)) := by
  let z := Eval.zipRows (l:=l) (a:=p) (b:=q) f g (C.int 0) len
  let h := z.items.use.right
  have e := z.map (len.down (by simp)) (fun _ x => x.1+x.2) (h.left.iAdd h.right)
  exact e.change (fun i => by simp [Function.comp_def])

def Eval.iRowMul {A : Type} (l : I → List A) (p q : I → A → ℤ)
    (f : Eval C (fun i => (l i).map (p i))) (g : Eval C (fun i => (l i).map (q i)))
    (len : Budget C (fun i => (l i).length)) :
    Eval C (fun i => (l i).map (fun x => p i x * q i x)) := by
  let z := Eval.zipRows (l:=l) (a:=p) (b:=q) f g (C.int 0) len
  let h := z.items.use.right
  have e := z.map (len.down (by simp)) (fun _ x => x.1*x.2) (h.left.iMul h.right)
  exact e.change (fun i => by simp [Function.comp_def])

end RealT4.Circuit
