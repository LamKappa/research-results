import RP.SF167.OrdersTheorem
namespace R67.Matrix
noncomputable section
open Finset
open scoped Classical
variable {V E D X Y : Type}

inductive Id (E D : Type)
  | original (e : E)
  | edge (e : E)
  | flow (d : D) (e : E)
  | refund (i : Mask D)
  | top
  | child (i : Slot) (id : Id E D)

structure Form (X : Type) where
  base : ℚ
  terms : List (X × ℚ)

namespace Form
def eval (x : X → ℚ) (f : Form X) :=
  f.base + (f.terms.map fun t => t.2 * x t.1).sum

def constant (c : ℚ) : Form X := ⟨c,[]⟩
def var (i : X) : Form X := ⟨0,[(i,1)]⟩
def sum {I : Type} [QCode I] (A : Finset I) (v : I → X) (w : I → ℚ) : Form X :=
  ⟨0,A.serial.map fun i => (v i,w i)⟩
def shift (f : Form X) (t : ℚ) : Form X := ⟨f.base+t,f.terms⟩
def plus (f g : Form X) : Form X := ⟨f.base + g.base,f.terms ++ g.terms⟩
def times (c : ℚ) (f : Form X) : Form X :=
  ⟨c*f.base,f.terms.map fun t => (t.1,c*t.2)⟩
def rename (σ : X → Y) (f : Form X) : Form Y :=
  ⟨f.base,f.terms.map fun t => (σ t.1,t.2)⟩

@[simp] theorem eval_var (i : X) (x : X → ℚ) : (var i).eval x = x i := by simp [var,eval]
@[simp] theorem eval_constant (c : ℚ) (x : X → ℚ) :
    (constant c).eval x=c := by simp [constant,eval]
@[simp] theorem eval_sum {I : Type} [QCode I] (A : Finset I) (v : I → X) (w : I → ℚ) (x : X → ℚ) :
    (sum A v w).eval x = ∑ i ∈ A, w i * x (v i) := by
  simp [eval,sum,Function.comp_def]

@[simp] theorem eval_shift (t) (f : Form X) (x : X → ℚ) :
    (f.shift t).eval x = f.eval x + t := by
  simp only [eval,shift];ring
@[simp] theorem eval_plus (f g : Form X) (x : X → ℚ) :
    (f.plus g).eval x = f.eval x + g.eval x := by
  simp only [eval,plus,List.map_append,List.sum_append];ring
@[simp] theorem eval_times (t) (f : Form X) (x : X → ℚ) :
    (times t f).eval x = t * f.eval x := by
  have he (l : List (X × ℚ)) :
      (l.map (fun a => t*a.2*x a.1)).sum=t*(l.map (fun a => a.2*x a.1)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,mul_add,mul_assoc]
  simp only [eval,times,List.map_map,Function.comp_def,he,mul_add]
@[simp] theorem eval_rename (σ : X → Y) (x : Y → ℚ) (f : Form X) :
    (f.rename σ).eval x=f.eval (x ∘ σ) := by simp [eval,rename,Function.comp_def]
end Form

structure Line (X : Type) where
  left : Form X
  right : Form X

abbrev Rows (X : Type) := List (Line X)
abbrev Values (E D : Type) := Id E D → ℚ

def holds (R : Rows X) (x : X → ℚ) :=
  ∀ r ∈ R, r.left.eval x ≤ r.right.eval x

def renamed (σ : X → Y) (R : Rows X) : Rows Y :=
  R.map fun r => ⟨r.left.rename σ,r.right.rename σ⟩

theorem rename_ok (σ : X → Y) (R : Rows X) (x : Y → ℚ) :
    holds (renamed σ R) x ↔ holds R (x ∘ σ) := by
  simp [holds,renamed]

theorem both (R S : Rows X) (x : X → ℚ) :
    holds (R ++ S) x ↔ holds R x ∧ holds S x := by
  simp only [holds,List.mem_append]
  exact ⟨fun h => ⟨fun r hr => h r (.inl hr),fun r hr => h r (.inr hr)⟩,
    fun h r hr => hr.elim (h.1 r) (h.2 r)⟩

def each {I : Type} [QCode I] (A : Finset I) (f : I → Rows X) := A.serial.flatMap f

theorem every {I : Type} [QCode I] (A : Finset I) (f : I → Rows X) (x : X → ℚ) :
    holds (each A f) x ↔ ∀ i ∈ A, holds (f i) x := by
  simp only [holds,each,List.mem_flatMap,mem_serial]
  constructor
  · exact fun h i hi r hr => h r ⟨i,hi,hr⟩
  · rintro h r ⟨i,hi,hr⟩;exact h i hi r hr

theorem extent {I : Type} [QCode I] (A : Finset I) (f : I → Rows X) {m : ℕ}
    (h : ∀ i ∈ A, (f i).length ≤ m) :
    (each A f).length ≤ A.card*m := by
  rw [show (each A f).length = ∑ i ∈ A, (f i).length by simp [each,List.length_flatMap]]
  exact (sum_le_sum h).trans_eq (by simp)
end
end R67.Matrix
