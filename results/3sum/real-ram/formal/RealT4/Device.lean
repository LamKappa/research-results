import RealT4.GridEval

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Ordered RealT4.Board

variable {I J X Y : Type} [Fmt X] [Fmt Y] {C : Context I X} {D : Context J Y}
  {g : I → Grid}

/-- Public budget for one round with one free point. -/
structure Device (C : Context I X) (g : I → Grid) extends View C g where
  pos : ∀ i, 0 < tick (g i)
  mp : ∀ i, 0 < blocks (g i)
  dp : ∀ i, 0 < side (g i)
  room : Short C C.vol
  amt : Budget C (fun i => blocks (g i)*side (g i)*side (g i))

def Device.pull (v : Device C g) (D : Context J Y) (q : J → I)
    (e : ∀ j, D.level j=C.level (q j)) (hv : ∀ j, D.vol j=C.vol (q j))
    (env : Eval D.unit (fun j => C.data (q j))) : Device D (fun j => g (q j)) :=
  ⟨v.toView.pull D q e env,fun j => v.pos _,fun j => v.mp _,fun j => v.dp _,
    ⟨v.room.k,fun j => by rw [e,hv];exact v.room.le _⟩,
    ⟨v.amt.k,fun j => by rw [e,hv];exact v.amt.le _⟩⟩

def Device.slots (v : Device C g) : Budget C (fun i => blocks (g i)*side (g i)) :=
  v.amt.down (fun _ => Nat.le_mul_of_pos_right _ (v.dp _))
def Device.blocks (v : Device C g) : Budget C (fun i => Board.blocks (g i)) :=
  v.slots.down (fun _ => Nat.le_mul_of_pos_right _ (v.dp _))
def Device.side (v : Device C g) : Budget C (fun i => Board.side (g i)) :=
  v.slots.down (fun _ => Nat.le_mul_of_pos_left _ (v.mp _))
def Device.area (v : Device C g) : Budget C (fun i => Board.side (g i)*Board.side (g i)) :=
  v.amt.down (fun _ => Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (v.mp _)))

def Device.fixed (v : Device C g) : Eval C (fun i => fixedRows (g i)) :=
  (v.m.range v.blocks).product (v.d.range v.side)
    (v.blocks.down (by simp)) (v.slots.down (by simp))

def Device.board (v : Device C g) : Eval C (fun i => square (Board.side (g i))) :=
  (v.d.range v.side).product (v.d.range v.side)
    (v.side.down (by simp)) (v.area.down (by simp))

def Device.all (v : Device C g) : Eval C (fun i => rows (g i)) :=
  v.fixed.product (v.d.range v.side)
    (v.slots.down (by simp)) (v.amt.down (by simp))

def Device.gaps (v : Device C g) (r : Bool) :
    Eval C (fun i => (rows (g i)).map (gapRec (g i) r)) := by
  let a := v.all
  apply a.map (v.amt.down (by simp)) (fun i => gapRec (g i) r)
  let D := a.items
  let w := v.toView.pull D (fun p => p.val.1) (fun _ => rfl) D.unit.use.left
  let x := D.use.right
  exact (w.gap r x.left.left x.right x.left.right).both (D.const 0)

def Device.deltas (v : Device C g) : Eval C (fun i => Board.deltas (g i)) :=
  (v.gaps false).append (v.gaps true) (v.amt.down (by simp))
def Device.deltaCost (v : Device C g) :
    Budget C (fun i => (Board.deltas (g i)).length) :=
  (v.amt.add v.amt).down (by simp [Board.deltas])

/-- Materialized sorted directory. Equal real keys share a rank.
Records can have arbitrary multiplicity. -/
structure Catalog (C : Context I X) (source : I → Block) where
  width : Width C
  items : I → Block
  ok : ∀ i, ordered (items i)
  perm : ∀ i, (items i).Perm (source i)
  length : ∀ i, (items i).length < 2^width.n i
  table : Eval C.unit (fun i => vec (width.n i) (items i))

variable {source : I → Block}

def Catalog.pull (v : Catalog C source) (D : Context J Y) (q : J → I)
    (e : ∀ j, D.level j=C.level (q j)) (env : Eval D.unit (fun j => C.data (q j))) :
    Catalog D (fun j => source (q j)) :=
  ⟨v.width.per D q e env,v.items ∘ q,fun j => v.ok (q j),fun j => v.perm (q j),
   fun j => v.length (q j),Eval.unitUse (C:=C) v.table D.unit q e env⟩

def Catalog.ref (v : Catalog C source) (i : I) := vec (v.width.n i) (v.items i)
def Catalog.code (v : Catalog C source) (i : I) (x : ℝ) := low (v.ref i) x
def Catalog.ceiling (v : Catalog C source) (i : I) (x : ℝ) := high (v.ref i) x

theorem Catalog.code_eq (v : Catalog C source) (i : I) (x : ℝ) :
    v.code i x = rank (v.items i) x := low_eq (v.ok i) (v.length i) _
theorem Catalog.ceil_eq (v : Catalog C source) (i : I) (x : ℝ) :
    v.ceiling i x = Ordered.upper (v.items i) x := high_eq (v.ok i) (v.length i) _
theorem Catalog.present (v : Catalog C source) (i : I) {x : ℝ} (h : occurs (source i) x) :
    occurs (v.items i) x := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,(v.perm i).mem_iff.mpr ha,he⟩
theorem Catalog.compare (v : Catalog C source) (i : I) {x y : ℝ} (hx : occurs (source i) x) :
    v.code i x < v.code i y ↔ x < y := by
  rw [v.code_eq,v.code_eq]
  exact rank_lt (v.ok _) (v.present _ hx) _
theorem Catalog.atMost (v : Catalog C source) (i : I) {x y : ℝ} (hx : occurs (source i) x) :
    v.code i x < v.ceiling i y ↔ x ≤ y := by
  rw [v.code_eq,v.ceil_eq]
  exact rank_upper (v.ok _) (v.present _ hx) _
theorem Catalog.code_lt (v : Catalog C source) (i : I) (x : ℝ) :
    v.code i x < 2^v.width.n i := by
  rw [v.code_eq];exact (rank_le _ _).trans_lt (v.length i)
theorem Catalog.ceil_lt (v : Catalog C source) (i : I) (x : ℝ) :
    v.ceiling i x < 2^v.width.n i := by
  rw [v.ceil_eq];exact (upper_le _ _).trans_lt (v.length i)

def sortedProgram (f : Eval C source) (b : Budget C (fun i => (source i).length))
    (w : Short C C.vol) :=
  f.ascend b w (b.small w).k (b.small w).le

def sortedCatalog (f : Eval C source) (b : Budget C (fun i => (source i).length))
    (w : Short C C.vol) : Catalog (sortedProgram f b w).also source := by
  let p := sortedProgram f b w
  let k := (b.small w).k
  have h : ∀ i, (source i).length < 2^addr (C.level i) k := fun i =>
    ((b.small w).le i).trans_lt ((words_mono _ (Nat.le_add_right k 2)).trans_lt (addr_spec _ _).full)
  exact ⟨Width.publicSize p.also k,fun i => sorted (addr (C.level i) k) (source i),
    fun i => sorted_ok (h i).le,fun i => stage_perm _ _,
    fun i => (stage_perm _ _).length_eq.trans_lt (h i),p.also.unit.use.right⟩

end RealT4.Circuit
