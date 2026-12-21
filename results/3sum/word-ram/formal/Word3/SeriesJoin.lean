import Word3.SeriesBlock
import Word3.ProbeAxes

/-! Read and concatenate dynamic vectors in their actual digit order. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Ram.Series
variable {X A : Type} {C : Context X} {m n : X → ℕ}
    {f : (x : X) → Fin (m x) → A} {g : (x : X) → Fin (n x) → A}

def resize {a b : ℕ} (e : a=b) (x : Fin a → A) := fun i => x (Fin.cast e.symm i)

theorem cast (h : Series C f) (e : ∀ x, m x = n x) :
    Series C (N:=n) (fun x => resize (e x) (f x)) :=
  ⟨fun {_ _ π} h₁ j hj => h.get h₁ (fun y => Fin.cast (e (π y)).symm (j y)) hj⟩

theorem append (h : Series C f) (k : Series C g) (hm : NatFast C m) :
    Series C (N:=fun x => m x+n x) (fun x => Fin.append (f x) (g x)) := by
  constructor
  intro Y E π e j hj w
  let P : Y → Prop := fun y => (j y).val < m (π y)
  have dec : Tests E P := hj.lt (e.nat hm)
  apply NatFast.cases dec
  · let i : (y : {y // P y}) → Fin (m (π y.val)) := fun y => ⟨(j y.val).val,y.property⟩
    have enter := E.enter P
    have idx : NatFast (E.under P) (fun y => (i y).val) := enter.nat hj
    apply (h.get (e.chain enter) i idx w).change
    intro y
    have eq : j y.val = (i y).castAdd (n (π y.val)) := Fin.ext rfl
    dsimp only
    rw [eq,Fin.append_left]
  · let Q := fun y => ¬P y
    let i : (y : {y // Q y}) → Fin (n (π y.val)) :=
      fun y => ⟨(j y.val).val-m (π y.val),by
        have a : ¬(j y.val).val < m (π y.val) := y.property
        omega⟩
    have enter := E.enter Q
    have idx : NatFast (E.under Q) (fun y => (i y).val) := enter.nat (hj.sub (e.nat hm))
    apply (k.get (e.chain enter) i idx w).change
    intro y
    have eq : j y.val = Fin.natAdd (m (π y.val)) (i y) := by
      apply Fin.ext
      exact (Nat.add_sub_of_le (Nat.le_of_not_gt y.property)).symm
    dsimp only
    rw [eq,Fin.append_right]

variable {v : (x : X) → Fin (m x+n x) → A}
theorem initial (h : Series C v) :
    Series C (N:=m) (fun x i => v x (i.castAdd (n x))) :=
  ⟨fun {_ _ π} e j hj => h.get e (fun y => (j y).castAdd (n (π y))) hj⟩

theorem remaining (h : Series C v) (hm : NatFast C m) :
    Series C (N:=n) (fun x i => v x (Fin.natAdd (m x) i)) :=
  ⟨fun {_ _ π} e j hj => h.get e (fun y => Fin.natAdd (m (π y)) (j y))
    ((e.nat hm).add hj)⟩

theorem chunks {d : ℕ} [Fintype A] {u : (x : X) → Fin (m x * d) → A}
    (h : Series C u) :
    Series C (N:=m) (fun x i j => u x (finProdFinEquiv (i,(j:Fin d)))) := by
  constructor
  intro Y E π e i hi
  apply Static.pi
  intro j
  exact h.get e (fun y => finProdFinEquiv (i y,j))
    ((NatFast.const E j.val).add ((NatFast.const E d).mul hi))

theorem flatten {d : ℕ} [Fintype A] {u : (x : X) → Fin (m x) → Fin d → A}
    (h : Series C u) :
    Series C (N:=fun x => m x*d)
      (fun x i => u x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) := by
  constructor
  intro Y E π e i hi
  have row := h.get e (fun y => (finProdFinEquiv.symm (i y)).1) (hi.div (NatFast.const E d))
  have col : Static E (fun y => (finProdFinEquiv.symm (i y)).2) :=
    Static.decode Fin.val Fin.val_injective (hi.mod (NatFast.const E d)
      (fun y => Nat.zero_lt_of_lt (finProdFinEquiv.symm (i y)).2.isLt))
  exact (row.pair col).map (fun z => z.1 z.2)

end Word3.Ram.Series
