import RealT4.Instructions

/-!
The input port accepts ordinary scalars, tuples and lists. A tuple emits a
pair tag before its components. A list emits a pair tag for each cons and
a nil tag at the end. The source is read once in prefix order. Tags do
not contain computed addresses. Child addresses come from the return
registers of the loader.
-/
namespace RealT4.Ports
open Machine Machine.Phys

/-- The ordinary input representation. The tail argument expresses
concatenation without any scan of the previous prefix. -/
def feed : Data → List Cell → List Cell
  | .nat n, l => .nat n :: l
  | .int z, l => .int z :: l
  | .real x, l => .real x :: l
  | .flag x, l => .flag x :: l
  | .nil, l => .nil :: l
  | .leaf x, l => .leaf 0 :: feed x l
  | .pair x y, l => .pair 0 0 :: feed x (feed y l)

theorem feed_length (d : Data) (l : List Cell) : (feed d l).length = d.cells + l.length := by
  induction d generalizing l <;> simp [feed, Data.cells, *] <;> omega

/-- The stack has four fields per frame: return label, two loop words
and a saved pointer. Push and pop each move four fields, adjust the
stack pointer once, and transfer control. Unused fields are padded. -/
def call := (4 + 1 + 1) + (4 + 1 + 1)

/-- One tag (including sign), two short fields and one real. Allocate
by retaining the old next pointer, writing the four fields and advancing. -/
def put := 1 + 4 + 1

/-- Reading and writing the four fields, stepping the cursors, up to
nine tag tests with jumps, two calls and their returns. The schedule
pads unused slots. -/
def stage := 4 + 4 + 2 + 2*9 + 2*call

/-- Typed serialization from the actual scalars, pairs and lists. The
list suffix, clock and stack depth are proof indices. Pair and cons both
output their tag first, then serialize the two children in order. -/
inductive Expose : {X : Type} → [Fmt X] → X → List Cell → List Cell → ℕ → ℕ → Prop
  | nat {n : ℕ} {l} : Expose n l (.nat n :: l) stage 1
  | int {z : ℤ} {l} : Expose z l (.int z :: l) stage 1
  | real {x : ℝ} {l} : Expose x l (.real x :: l) stage 1
  | flag {x : Bool} {l} : Expose x l (.flag x :: l) stage 1
  | pair [Fmt X] [Fmt Y] {x : X} {y : Y} {l m r s t a b} :
      Expose x m r s a → Expose y l m t b →
      Expose (x,y) l (.pair 0 0 :: r) (s+t+stage) (max a b + 1)
  | nil [Fmt X] {l} : Expose ([] : List X) l (.nil :: l) stage 1
  | cons [Fmt X] {x : X} {xs : List X} {l m r s t a b} :
      Expose x m r s a → Expose xs l m t b →
      Expose (x::xs) l (.pair 0 0 :: r) (s+t+stage) (max a b + 1)

/-- Both passes recurse on exactly the same shape. -/
def frames : Data → ℕ
  | .leaf a => frames a + 1
  | .pair a b => max (frames a) (frames b) + 1
  | _ => 1

theorem frames_le (d : Data) : frames d ≤ d.cells := by
  induction d <;> simp only [frames,Data.cells] <;> omega

/-- A format must be realized by the fixed serialization rules above.
There is no case for computing a user-provided function. -/
class Standard (X : Type) [Fmt X] : Prop where
  stream : ∀ (x : X) (l : List Cell),
    Expose x l (feed (pack x) l) (stage * (pack x).cells) (frames (pack x))

instance : Standard ℕ := ⟨fun _ _ => .nat⟩
instance : Standard ℤ := ⟨fun _ _ => .int⟩
instance : Standard ℝ := ⟨fun _ _ => .real⟩
instance : Standard Bool := ⟨fun _ _ => .flag⟩

instance [Fmt X] [Fmt Y] [Standard X] [Standard Y] : Standard (X × Y) where
  stream x l := by
    have f := Standard.stream x.1 (feed (pack x.2) l)
    have g := Standard.stream x.2 l
    have hc : (pack x).cells = (pack x.1).cells + (pack x.2).cells + 1 := rfl
    rw [hc,Nat.mul_succ,Nat.mul_add]
    exact .pair f g

instance [Fmt X] [Standard X] : Standard (List X) where
  stream xs l := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      have f := Standard.stream x (feed (pack xs) l)
      have hc : (pack (x::xs)).cells = (pack x).cells + (pack xs).cells + 1 := rfl
      rw [hc,Nat.mul_succ,Nat.mul_add]
      exact .cons f ih

/-- Fetch one source row, advance and dispatch on the finite tag. -/
def pull := 4 + 1 + 2*9

abbrev Fit := Ram.Fits

variable {M : ℕ} {H : Heap} {c : Cell}

theorem Fit.back (h : Fit M (H.push c)) : Fit M H := h.prev (Ext.push H c)

inductive Atom : Cell → Prop
  | nat (n) : Atom (.nat n)
  | int (z) : Atom (.int z)
  | real (x) : Atom (.real x)
  | flag (b) : Atom (.flag b)
  | nil : Atom .nil

/-- Source suffix, heap, residual suffix, final heap, returned pointer,
bank-operation count and maximum stack depth. A pair suspends its first
pointer across the second call. No input token can supply a link. -/
inductive Read (M : ℕ) :
    List Cell → Heap → List Cell → Heap → ℕ → ℕ → ℕ → Prop
  | atom {H c l} : Atom c → Fit M (H.push c) →
      Read M (c :: l) H l (H.push c) H.next (pull + put) 1
  | leaf {H I i l r k a} :
      Read M l H r I i k a → Fit M (I.push (.leaf i)) →
      Read M (.leaf 0 :: l) H r (I.push (.leaf i)) I.next
        (pull + call + k + put) (a+1)
  | pair {H I J i j l m r k t a b} :
      Read M l H m I i k a → Read M m I r J j t b → Fit M (J.push (.pair i j)) →
      Read M (.pair 0 0 :: l) H r (J.push (.pair i j)) J.next
        (pull + call + k + call + t + put) (max a b + 1)

/-- All four fields at the input port are ordinary bank entries too.
A token carrying a scalar can only be copied to a legal store row.
Link tags in the stream carry two zero fields. -/
def Short (M : ℕ) (l : List Cell) : Prop :=
  ∀ c ∈ l, (Ram.fields c).a ≤ M ∧ (Ram.fields c).b ≤ M

theorem Read.short {l H r J p k a} (s : Read M l H r J p k a) (e : Short M r) :
    Short M l := by
  induction s with
  | @atom H c l _ f =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa [Ram.banks,Heap.push] using f.short (i:=H.next) (Nat.lt_succ_self _)
    · exact e _ hx
  | leaf _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [Ram.fields]
    · exact ih e _ hx
  | pair _ _ _ i j =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [Ram.fields]
    · exact i (j e) _ hx

theorem Read.stack {l H r J p k a} (s : Read M l H r J p k a) : 4*a ≤ k := by
  induction s <;> simp only [pull,call,put] at * <;> omega

def parseTime : Data → ℕ
  | .leaf a => pull + call + parseTime a + put
  | .pair a b => pull + call + parseTime a + call + parseTime b + put
  | _ => pull + put

def loadTime (d : Data) := stage * d.cells + parseTime d

theorem load_lower (d : Data) : d.cells ≤ loadTime d := by
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < stage)).trans (Nat.le_add_right _ _)

theorem load_upper (d : Data) (H : Heap) : loadTime d ≤ 512 * (load H d).cost := by
  induction d generalizing H with
  | leaf a ih =>
    change _ ≤ 512 * ((load H a).cost + 1)
    have := ih H
    simp only [loadTime,parseTime,Data.cells,stage,pull,call,put] at *
    omega
  | pair a b ia ib =>
    change _ ≤ 512 * ((load H a).cost + (load (load H a).heap b).cost + 1)
    have := ia H
    have := ib (load H a).heap
    simp only [loadTime,parseTime,Data.cells,stage,pull,call,put] at *
    omega
  | _ => simp [loadTime,parseTime,Data.cells,stage,load,emit,pull,call,put]

theorem read_ok (d : Data) (l : List Cell) (f : Fit M (load H d).heap) :
    Fit M H ∧ Read M (feed d l) H l (load H d).heap (load H d).ptr (parseTime d) (frames d) := by
  induction d generalizing H l with
  | nat n => exact ⟨Fit.back (c:=.nat n) f, .atom (.nat n) f⟩
  | int z => exact ⟨Fit.back (c:=.int z) f, .atom (.int z) f⟩
  | real x => exact ⟨Fit.back (c:=.real x) f, .atom (.real x) f⟩
  | flag b => exact ⟨Fit.back (c:=.flag b) f, .atom (.flag b) f⟩
  | nil => exact ⟨Fit.back (c:=.nil) f, .atom .nil f⟩
  | leaf x ih =>
    change Fit M ((load H x).heap.push (.leaf (load H x).ptr)) at f
    obtain ⟨h,r⟩ := ih l f.back
    exact ⟨h,.leaf r f⟩
  | pair x y ix iy =>
    let u := load H x
    let v := load u.heap y
    change Fit M (v.heap.push (.pair u.ptr v.ptr)) at f
    obtain ⟨h,t⟩ := iy (H:=u.heap) l f.back
    obtain ⟨e,r⟩ := ix (H:=H) (feed y l) h
    exact ⟨e,.pair r t f⟩

/-- A realized input path. The first phase emits the raw rows, the
second consumes every one of them. The phases use disjoint time slots
and reuse the same stack. -/
def Transfer (M : ℕ) (d : Data) (H J : Heap) (p k a : ℕ) : Prop :=
  Short M (feed d []) ∧
  ∃ t, k = stage*d.cells + t ∧ Read M (feed d []) H [] J p t a ∧
    ∀ {X : Type} [Fmt X] [Standard X] (x : X), pack x = d →
      Expose x [] (feed d []) (stage*d.cells) a

theorem transfer_ok (d : Data) (f : Fit M (load H d).heap) :
    Fit M H ∧ ∃ a ≤ d.cells, Transfer M d H (load H d).heap (load H d).ptr (loadTime d) a := by
  obtain ⟨j,t⟩ := read_ok d [] f
  refine ⟨j,frames d,frames_le d,t.short (by simp [Short]),parseTime d,rfl,t,?_⟩
  intro X _ _ x hx
  subst d
  exact Standard.stream x []

def Load (M : ℕ) (d : Data) (o : Out) (k : ℕ) : Prop :=
  (feed d []).length ≤ k ∧
  ∃ a, 4*a ≤ k ∧ Transfer M d Heap.empty o.heap o.ptr k a

theorem load_ok (d : Data) (s : Sound M (load Heap.empty d).heap)
    (h : (load Heap.empty d).heap.next ≤ M) :
    Load M d (load Heap.empty d) (loadTime d) ∧
    loadTime d ≤ 512 * (load Heap.empty d).cost := by
  obtain ⟨_,a,ha,r⟩ := transfer_ok d (H:=Heap.empty) (M:=M) ⟨s,h⟩
  have price : 4*a ≤ loadTime d :=
    (Nat.mul_le_mul (by decide : 4 ≤ stage) ha).trans (Nat.le_add_right _ _)
  exact ⟨⟨by simpa [feed_length] using load_lower d, a, price, r⟩,
    load_upper d _⟩

end RealT4.Ports
