import RealT4.ZeroScale

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Ordered RealT4.Board RealT4.Scale
variable {I J X Y : Type} [Fmt X] [Fmt Y] {C : Context I X}
  {k : I → ℕ} {x : I → Instance} {l : I → Block}

def fitAt (h : ℕ) := 2^h-1
theorem fitAt_spec {h : ℕ} (hh : 2 ≤ h) : Spec (fitAt h) h := by
  have := Nat.lt_two_pow_self (n:=h)
  unfold fitAt; exact ⟨by omega,by omega,by omega⟩

/-- Common input contract. Public size and value lists are separate. -/
structure Public (C : Context I X) (k : I → ℕ) (x : I → Instance) where
  pos : ∀ i, 0 < k i
  shape : ∀ i, C.level i = height (k i)
  access : Eval C.unit x
  valid : ∀ i, Fits (Scale.size (k i)) (x i)
  room : Short C C.vol
  floor : ∀ i, Scale.size (k i) ≤ C.vol i

def Public.pull (p : Public C k x) (D : Context J Y) (q : J → I)
    (e : ∀ j, D.level j=C.level (q j)) (hv : ∀ j, D.vol j=C.vol (q j))
    (env : Eval D.unit (fun j => C.data (q j))) :
    Public D (fun j => k (q j)) (fun j => x (q j)) :=
  ⟨fun _ => p.pos _,fun j => (e j).trans (p.shape _),
    Eval.unitUse (C:=C) p.access D.unit q e env,fun j => p.valid _,
    ⟨p.room.k,fun j => by rw [e,hv];exact p.room.le _⟩,
    fun j => by rw [hv];exact p.floor _⟩

def Public.over (p : Public C k x) (q : J → I) :
    Public (C.over q) (fun j => k (q j)) (fun j => x (q j)) :=
  p.pull _ q (fun _ => rfl) (fun _ => rfl) (C.over q).unit.use

def Public.withZero (p : Public C k x) : Public C.zeroCtx k x :=
  p.pull C.zeroCtx id (fun _ => rfl) (fun _ => rfl) C.zeroCtx.unit.use.left

def Public.read (p : Public C k x) : Eval C x := Eval.free (C:=C) p.access

def Public.capacity (p : Public C k x) : Budget C (fun i => Scale.size (k i)) :=
  (Budget.base _).down p.floor
def Public.lengthA (p : Public C k x) : Budget C (fun i => (A (x i)).length) :=
  p.capacity.down (fun i => (p.valid i).1.1)
def Public.lengthB (p : Public C k x) : Budget C (fun i => (B (x i)).length) :=
  p.capacity.down (fun i => (p.valid i).2.1.1)
def Public.lengthC (p : Public C k x) : Budget C (fun i => (Board.C (x i)).length) :=
  p.capacity.down (fun i => (p.valid i).2.2.1)
def Public.scale (p : Public C k x) : Eval C k :=
  (C.h.div (C.const 6)).change (fun i => by rw [p.shape];unfold height; omega)
theorem Public.h2 (p : Public C k x) (i : I) : 2 ≤ C.level i := by
  have := p.pos i;rw [p.shape];unfold height;omega

def Public.pow (p : Public C k x) (a : ℕ) (ha : a ≤ 6) : Eval C (fun i => 2^(a*k i)) := by
  have h : ∀ i, a*k i ≤ C.level i := fun i => by
    rw [p.shape]
    exact (Nat.mul_le_mul_right _ ha).trans (Nat.le_succ _)
  exact ((C.const a).mul p.scale).pow2 ((Tiny.level C).down h)
    ⟨1,fun i => Nat.pow_le_pow_right (by decide) (by have := h i; omega)⟩

def Public.array (p : Public C k x) (f : Eval C l) (hl : ∀ i, (l i).length ≤ Scale.size (k i)) :
    Eval C (fun i => vec (C.level i) (sorted (C.level i) (l i))) := by
  let len := p.capacity.down hl
  let a := f.sort len C.h (Tiny.level C)
  have hx : ∀ i, (sorted (C.level i) (l i)).length ≤ Scale.size (k i) :=
    fun i => (stage_perm _ _).length_eq.le.trans (hl i)
  let sz := p.capacity.down hx
  let cost := (Budget.const C 16).add (sz.times
    ((Budget.const C.unit 85).add ((Tiny.level C).times (Budget.const C.unit.unit 160))))
  have m : Short C (fun i => fitAt (C.level i)) :=
    ⟨1,fun i => ((fitAt_spec (p.h2 i)).full.le).trans
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
  let indexedData := (C.h.both a).chip indexP
    (fun i => indexed (C.level i) (sorted (C.level i) (l i))) cost m
      (fun i => index_runs (fitAt_spec (p.h2 i)) _ (by
        have hb : Scale.size (k i)<2^C.level i := by rw [p.shape];exact size_small _
        unfold fitAt
        exact (hx i).trans (Nat.le_sub_one_of_lt hb)))
  exact C.h.both ((a.len sz p.room).both indexedData)

def Public.prepare (p : Public C k x) {m d : I → ℕ}
    (em : Eval C m) (ed : Eval C d) (z : Eval C (fun _ => (0:ℝ))) :
    Eval C (fun i => Board.prepare (C.level i) (m i) (d i) (unitScale (x i)) (x i)) :=
  (em.both ed).both ((p.read.unitScale p.lengthA p.lengthB z).both
    ((p.array p.read.left (fun i => (p.valid i).1.1)).both
      (p.array p.read.right.left (fun i => (p.valid i).2.1.1))))

end RealT4.Circuit
