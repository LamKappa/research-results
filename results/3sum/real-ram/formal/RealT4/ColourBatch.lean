import RealT4.ColourCompiler

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Colour RealT4.Scale
variable {I X : Type} [Fmt X] {C : Context I X} {k : I → ℕ} {l : I → List ℝ}

structure Uncoloured (C : Context I X) (k : I → ℕ) (l : I → List ℝ) where
  pos : ∀ i, 0 < k i
  shape : ∀ i, C.level i = height (k i)
  access : Eval C.unit l
  valid : ∀ i, (l i).length ≤ Scale.size (k i)
  room : Short C C.vol
  floor : ∀ i, Scale.size (k i) ≤ C.vol i

def Uncoloured.length (p : Uncoloured C k l) : Budget C (fun i => (l i).length) :=
  (Budget.base C).down (fun i => (p.valid i).trans (p.floor i))

def Uncoloured.tag (p : Uncoloured C k l) : Batch C (fun i => Board.label (l i)) :=
  ⟨(Eval.free (C:=C) p.access).label p.length p.room,p.length.down (by simp)⟩

theorem length_flat {A B : Type} (xs : List A) (f : A → List B) (m : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ m) :
    (xs.flatMap f).length ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hx := h x (by simp)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul];omega

/-- One uniform three-list routine can be applied to every coloring on the same
random tape. No assumption about independence between colorings is used. -/
def Uncoloured.solve (p : Uncoloured C k l) (f : I → Paint → List Report)
    (subroutine : ∀ {J Y : Type} [Fmt Y] (D : Context J Y) (q : J → I)
      (_le : ∀ j, D.level j = C.level (q j)) (_hv : ∀ j, D.vol j = C.vol (q j))
      (_env : Eval D.unit (fun j => C.data (q j)))
      (a : J → Paint) (_ha : ∀ j, a j ∈ paints (C.level (q j)))
      (_valid : Public D (fun j => k (q j)) (fun j => Colour.split (Board.label (l (q j))) (a j))),
      Batch D (fun j => f (q j) (a j))) :
    Eval C (fun i => Colour.answer (l i) (C.level i) (f i)) := by
  let masks := C.paints
  let T := Items (fun i => paints (C.level i))
  let D := masks.iterCtx C.vol
  let q := fun j : T => j.val.1
  let a := fun j : T => j.val.2
  let raw := p.tag.reuse (D:=D) q D.use.left (fun _ => rfl) (fun _ => rfl)
  let divide := raw.divide D.unit.use.right (fun j => j.property)
  let E := divide.also
  let cases : Public E (fun j => k (q j)) (fun j => Colour.split (Board.label (l (q j))) (a j)) :=
    ⟨fun _ => p.pos _,fun _ => p.shape _,E.unit.use.right,
      fun j => fits_split (fit_label (p.valid _)) (a j),
      ⟨p.room.k,fun _ => p.room.le _⟩,fun _ => p.floor _⟩
  let inner := subroutine E q (fun _ => rfl) (fun _ => rfl) E.unit.use.left.left a (fun j => j.property) cases
  let bound := paintCost C
  let applyAll := masks.mapWork C.vol
    (b:=⟨bound.k,fun i => by rw [mul_comm];exact Nat.mul_le_mul_left _ (bound.bound i)⟩)
    f (divide.extend inner.eval)
  have bodyLen : ∀ i, (gathered (C.level i) (f i)).length ≤ bill (C.level i) (C.vol i)
      (inner.cost.k+bound.k) := by
    intro i
    have he : ∀ x ∈ paints (C.level i), (f i x).length ≤ bill (C.level i) (C.vol i) inner.cost.k :=
      fun x hx => inner.cost.le ⟨(i,x),hx⟩
    have hh := length_flat _ _ _ he
    rw [mul_comm] at hh
    exact hh.trans (b_mul le_rfl (bound.bound i))
  let cost : Budget C (fun i => (gathered (C.level i) (f i)).length) :=
    ⟨inner.cost.k+bound.k,bodyLen⟩
  have e : ∀ i, ((paints (C.level i)).map (f i)).flatten=gathered (C.level i) (f i) :=
    fun _ => List.flatMap_def.symm
  let all := applyAll.flatten (bound.budget.down (fun _ => (List.length_map _).le))
    (cost.down (fun i => (congrArg List.length (e i)).le))
  let reports : Batch C (fun i => gathered (C.level i) (f i)) := ⟨all.change e,cost⟩
  let ids : Batch C (fun i => List.range (l i).length) :=
    ⟨((Eval.free (C:=C) p.access).len p.length p.room).range p.length,p.length.down (by simp)⟩
  exact reports.reply ids

end RealT4.Circuit
