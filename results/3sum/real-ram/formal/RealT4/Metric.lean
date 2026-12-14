import RealT4.VegasSingle

/-! Discrete distance with possible equal values at distinct grid positions. -/
noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered RealT4.Circuit

def readReal (a : Axis) (j : ℕ) := (get a j zeroItem).1
def boundary (a : Axis) (x : ℝ) (s : ℕ) := readReal a (Sep.splitAt (low a x) s)
def arm (a : Axis) (x : ℝ) (s : ℕ) := |x-boundary a x s|
def arms (g : Grid) (a : Axis) : Block :=
  zeroItem :: ((deltas g ×ˢ List.range a.1).map (fun t => (arm a t.1.1 t.2,0)))

def Book (l : Block) (a : Axis) :=
  ∃ ys : Block, a=vec a.1 ys ∧ ys.Perm l ∧ ordered ys ∧ ys.length < 2^a.1

variable {l : Block} {a : Axis} {x y : ℝ} {i j : ℕ} {g : Grid} {c p q : Pt}

theorem Book.len (h : Book l a) : a.2.1 < 2^a.1 := by
  obtain ⟨ys,e,_,_,h⟩ := h
  exact (congrArg (fun z => z.2.1) e).trans_lt h

theorem Book.mem (h : Book l a) (hi : i < a.2.1) : occurs l (readReal a i) := by
  obtain ⟨ys,e,perm,_,hh⟩ := h
  have hl : a.2.1=ys.length := congrArg (fun z => z.2.1) e
  have hx := hi.trans_eq hl
  refine ⟨ys[i],perm.subset (List.getElem_mem _),?_⟩
  rw [readReal,e,get_eq hh.le _ hx]

theorem Book.covers (h : Book l a) (hx : occurs l x) :
    ∃ i < a.2.1, readReal a i=x := by
  obtain ⟨ys,e,perm,_,hh⟩ := h
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mpr hz)
  have hl : a.2.1=ys.length := congrArg (fun z => z.2.1) e
  exact ⟨i,hi.trans_eq hl.symm,by rw [readReal,e,get_eq hh.le _ hi]⟩

theorem Book.asc (h : Book l a) (hi : i < a.2.1) (hj : j < a.2.1) (hij : i ≤ j) :
    readReal a i ≤ readReal a j := by
  obtain ⟨ys,e,_,hs,hh⟩ := h
  have hl : a.2.1=ys.length := congrArg (fun z => z.2.1) e
  rw [readReal,readReal,e,get_eq hh.le _ (hi.trans_eq hl),get_eq hh.le _ (hj.trans_eq hl)]
  exact sorted_mono hs _ _ hij

theorem Book.first (h : Book l a) (hx : occurs l x) :
    low a x < a.2.1 ∧ readReal a (low a x)=x := by
  obtain ⟨ys,e,perm,hs,hh⟩ := h
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨hi,he⟩ := at_rank hs (show occurs ys z.1 from ⟨z,perm.mem_iff.mpr hz,rfl⟩)
  rw [e,low_eq hs hh,readReal,get_eq hh.le _ hi]
  exact ⟨hi,he hi⟩

theorem Book.at_index (h : Book l a) (hi : i < a.2.1) :
    i < low a x ↔ readReal a i < x := by
  obtain ⟨ys,e,_,hs,hh⟩ := h
  have hl : a.2.1=ys.length := congrArg (fun z => z.2.1) e
  rw [e,low_eq hs hh,readReal,get_eq hh.le _ (hi.trans_eq hl),rank_index hs]

theorem Book.less (h : Book l a) (hx : occurs l x) :
    low a x < low a y ↔ x < y := by
  obtain ⟨hi,he⟩ := h.first hx
  rw [h.at_index hi,he]

theorem Book.rank_bound (h : Book l a) (x : ℝ) : low a x < 2^a.1 := by
  obtain ⟨ys,e,_,hs,hh⟩ := h
  have e' : low a x = rank ys x := by rw [e,low_eq hs hh]
  exact e'.trans_lt ((rank_le _ _).trans_lt hh)

theorem Book.split (h : Book l a) (hx : occurs l x) (hy : occurs l y)
    (hs : Sep.cut (low a x) (low a y) i) :
    boundary a x i = boundary a y i ∧ x ≤ boundary a x i ∧ boundary a x i < y := by
  obtain ⟨he,h₁,h₂⟩ := Sep.pivot hs
  have tx := h.first hx
  have ty := h.first hy
  have top := h₂.trans ty.1
  refine ⟨congrArg (readReal a) he,?_,(h.at_index top).mp h₂⟩
  exact tx.2.symm.trans_le (h.asc tx.1 top h₁)

def raw (g : Grid) (a : Axis) (c p q : Pt) (j : ℕ) :=
  max (arm a (gap g false c.1 p.1 q.1) j) (arm a (gap g true c.2 q.2 p.2) j)

def separates (g : Grid) (a : Axis) (c p q : Pt) (j : ℕ) : Prop :=
  Sep.cut (low a (gap g false c.1 p.1 q.1)) (low a (gap g true c.2 q.2 p.2)) j

instance (g : Grid) (a : Axis) (c p q : Pt) (j : ℕ) : Decidable (separates g a c p q j) :=
  inferInstanceAs (Decidable (Sep.cut (low a (gap g false c.1 p.1 q.1))
     (low a (gap g true c.2 q.2 p.2)) j))

/-- Specification only. The program sums separated contributions in batches. -/
def forward (g : Grid) (a : Axis) (c p q : Pt) : ℝ :=
  ∑ j ∈ Finset.range a.1, if separates g a c p q j then raw g a c p q j else 0

def dist (g : Grid) (a : Axis) (c p q : Pt) : ℝ :=
  if value g c p < value g c q then forward g a c p q
  else if value g c q < value g c p then forward g a c q p else 0

theorem dist_symm (g : Grid) (a : Axis) (c p q : Pt) :
    dist g a c p q = dist g a c q p := by
  unfold dist
  split_ifs <;> first | rfl | linarith

@[simp] theorem dist_self (g : Grid) (a : Axis) (c p : Pt) : dist g a c p p = 0 := by
  simp [dist]

@[simp] theorem zero_arm (g : Grid) (a : Axis) : occurs (arms g a) 0 :=
  ⟨zeroItem, List.mem_cons_self, rfl⟩

theorem arm_mem (a : Axis) (hx : occurs (deltas g) x) (hi : i < a.1) :
    occurs (arms g a) (arm a x i) := by
  obtain ⟨w,hw,rfl⟩ := hx
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨(w,i),List.mem_product.mpr ⟨hw,List.mem_range.mpr hi⟩,rfl⟩),rfl⟩

theorem arm_nonneg (hx : occurs (arms g a) x) : 0 ≤ x := by
  obtain ⟨w,hw,rfl⟩ := hx
  rcases List.mem_cons.mp hw with rfl|hm
  · exact le_rfl
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm
    exact abs_nonneg _

end RealT4.Det
