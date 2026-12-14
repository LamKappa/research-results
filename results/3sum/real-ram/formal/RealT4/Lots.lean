import RealT4.WindowCount

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board
variable {I J X A B Q Y : Type} [Fmt X] [Fmt A] [Fmt B] [Fmt Q] [Fmt Y]
  {C : Context I X} {xs : I → List A} {ys : I → List B} {q : I → List Q}

structure Batch (C : Context I X) (xs : I → List A) where
  eval : Eval C xs
  cost : Budget C (fun i => (xs i).length)

def Batch.change (f : Batch C xs) {zs : I → List A} (h : ∀ i, xs i=zs i) :
    Batch C zs :=
  ⟨f.eval.change h,f.cost.down (fun i => by rw [h])⟩

def Batch.map (f : Batch C xs) (g : I → A → B)
    (e : Eval f.eval.items (fun p => g p.val.1 p.val.2)) :
    Batch C (fun i => (xs i).map (g i)) :=
  ⟨f.eval.map f.cost g e,f.cost.down (fun _ => (List.length_map _).le)⟩

def Batch.zip (f : Batch C xs) (g : Batch C ys) {d : I → B} (v : Eval C d)
    (he : ∀ i, (xs i).length=(ys i).length) :
    Batch C (fun i => (xs i).zip (ys i)) :=
  ⟨f.eval.zip g.eval v f.cost he, f.cost.down (fun _ => by simp)⟩

def Batch.zipWith {u : I → Q → A} {v : I → Q → B}
    (l : I → List Q) (f : Batch C (fun i => (l i).map (u i)))
    (g : Batch C (fun i => (l i).map (v i))) {d : I → B} (vd : Eval C d) :
    Batch C (fun i => (l i).map (fun t => (u i t,v i t))) :=
  (f.zip g vd (by simp)).change (fun _ => zip_maps _ _ _)

def Batch.attach (f : Batch C xs) (g : I → A → B)
    (v : Batch C (fun i => (xs i).map (g i))) {d : I → B} (vd : Eval C d) :
    Batch C (fun i => (xs i).map (fun t => (t,g i t))) :=
  Batch.zipWith (u:=fun _ => id) (v:=g) xs (f.change (by simp)) v vd

def Batch.gather (f : Batch C xs) (g : I → A → B)
    (v : Batch C (fun i => (xs i).map (g i))) {d : I → B} (vd : Eval C d)
    (k : I → A → B → Y)
    (e : Eval (f.attach g v vd).eval.items
      (fun p => k p.val.1 p.val.2.1 p.val.2.2)) :
    Batch C (fun i => (xs i).map (fun x => k i x (g i x))) :=
  ((f.attach g v vd).map (fun i z => k i z.1 z.2) e).change
     (fun _ => by simp [Function.comp_def])

def Eval.localAt {y : I → Y} (e : Eval C.unit y) (f : Batch C xs) :
    Eval f.eval.items (fun p => y p.val.1) :=
  Eval.unitUse (C:=C) e f.eval.items (fun p => p.val.1) (fun _ => rfl)
    f.eval.items.use.left

def View.localAt {g : I → Grid} (v : View C g) (f : Batch C xs) :
    View f.eval.items (fun p => g p.val.1) :=
  v.pull f.eval.items (fun p => p.val.1) (fun _ => rfl) f.eval.items.unit.use.left

def View.pointZero (C : Context I X) : Eval C (fun _ => ((0,0):Pt)) :=
  (C.const 0).both (C.const 0)

def Batch.over (f : Batch C xs) (q : J → I) :
    Batch (C.over q) (fun j => xs (q j)) := ⟨f.eval.over q, f.cost.over q⟩

def Batch.reuse {D : Context J Y} (f : Batch C xs) (p : J → I)
    (env : Eval D (fun j => C.data (p j))) (h : ∀ j, D.level j=C.level (p j))
    (hv : ∀ j, C.vol (p j)=D.vol j) :
    Batch D (fun j => xs (p j)) :=
  ⟨f.eval.reuse p env h (fun j => (hv j).le),
    ⟨f.cost.k,fun j => by rw [h,←hv];exact f.cost.le _⟩⟩

def Eval.next {n : I → ℕ} {v : I → ℕ → Y} (d : Eval C n) (s : StateOK C n v)
    {f : I → A} (e : Eval C.unit f) :
    Eval (d.rounds s C.vol).unit (fun j => f j.val.1) :=
  Eval.unitUse (C:=C) e _ (fun j : Turns n => j.val.1) (fun _ => rfl)
    (d.rounds s C.vol).unit.use.left

end RealT4.Circuit
