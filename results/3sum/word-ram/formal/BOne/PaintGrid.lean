import BOne.PaintAccess

/-! Exact signed values of a dense tensor operand on both sides,
obtained from the physical site fields and the evaluated shifts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size BOne.Arrays
variable {p m : ℕ} [hp : Fact p.Prime] {X Y : Type} {B : Context X} {G : Context Y}
    {π : Y → X} {s : X → ℕ} {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}

private theorem test_eq (q : Prop) (u v : Decidable q) (a b : ℤ) :
    @ite ℤ q u a b = @ite ℤ q v a b := by rw [Subsingleton.elim u v]

variable (L : Integral (tailKernel p m))

theorem rows (h : Readable B p m s D) (k : Marked B p m s P)
    {a : (x : X) → Fin (s x) → Ax (H p m) (E p m) (U p m)}
    {i : (x : X) → Fin (s x) → Fr p m}
    (v : Series B a) (t : Series B i) :
    Ram.Fast B (fun x => L.left (D x) (P x) (i x) (axis (a x))) ∧
    Ram.Fast B (fun x => L.right (D x) (P x) (i x) (axis (a x))) := by
  let z := fun x => (axis (a x)).1
  have z₁ := v.map (fun j => j.1.1)
  have z₂ := v.map (fun j => j.1.2)
  obtain ⟨f,g,_⟩ := color_at (z:=z) h k.toFrontMap z₁ z₂
  obtain ⟨_,ta,_,tb,_,_,ma,mb⟩ := h.fields B.self z z₁ z₂
  have la := k.last B.self (fun x => ((z x,(D x).a (P x) (z x)),0))
    (((v.map Prod.fst).pair f).pair (zeros B s))
  have lb := k.last B.self (fun x => ((z x,(D x).b (P x) (z x)),(z x).1))
    (((v.map Prod.fst).pair g).pair z₁)
  have va := product_map h.length (t.pair (ta.zip la (·+·))) (Function.uncurry L.fromData)
  have vb := product_map h.length (t.pair (tb.zip lb (·+·))) (Function.uncurry L.fromData)
  have m := v.map Prod.snd
  constructor
  · exact (Ram.Fast.ite (Series.equal h.length m f) (ma.mul va) (.const B 0)).change
      fun _ => test_eq _ _ _ _ _
  · exact (Ram.Fast.ite (Series.equal h.length m g) (mb.mul vb) (.const B 0)).change
      fun _ => test_eq _ _ _ _ _

def point {n : ℕ} (D : Seven.Data p m n) (P : Certificate.Dye p m n) (j : Fin (card p m n)) :=
  let v := (numbering p m n).symm j
  D.request P (loc v) (high v)

def target {n : ℕ} (D : Seven.Data p m n) (P : Certificate.Dye p m n) (j : Fin (card p m n)) :=
  D.field P (point D P j)

theorem signs (h : Readable B p m s D) (k : Marked B p m s P)
    {i : (x : X) → Fin (card p m (s x))} (hi : NatFast B (fun x => (i x).val)) :
    Series B (N:=s) (fun x => points _ (point (D x) (P x) (i x))) ∧
    Series B (N:=s) (fun x => target (D x) (P x) (i x)) := by
  have a := decode (i:=i) h.length hi
  let j := fun x => (numbering p m (s x)).symm (i x)
  exact request_at (z:=fun x => loc (j x)) (j:=fun x => high (j x)) h k
    (a.map fun v => v.1.1) (a.map fun v => v.1.2) (a.map Prod.snd)

theorem ready (h : Readable B p m s D) (k : Marked B p m s P) :
    Layer.Ready B L s (fun x => card p m (s x)) D P
      (fun x => point (D x) (P x)) (fun x => target (D x) (P x)) := by
  refine ⟨h.length.capacity (arity p m),?_,?_,?_,?_⟩
  · intro Y G π e i j hi hj
    exact (rows L (h.pull e) (k.pull e) hj hi).1
  · intro Y G π e i j hi hj
    exact (rows L (h.pull e) (k.pull e) hj hi).2
  · intro Y G π e j hj
    exact (signs (i:=j) (h.pull e) (k.pull e) hj).1
  · intro Y G π e j hj
    exact (signs (i:=j) (h.pull e) (k.pull e) hj).2

end BOne.Emitter
