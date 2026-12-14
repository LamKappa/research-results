import ST.Tape
/-! Invariance under numbering. The partition rows, all connectable
columns and their minimum costs correspond exactly, including zero costs. -/
namespace ST
open KSum Physical

def setEmbedding {A B : Type} (f : A ≃ B) : Finset A ↪ Finset B where
  toFun t := t.map f.toEmbedding
  inj' := fun s t e => by
    have eq := congrArg (fun u : Finset B => u.map f.symm.toEmbedding) e
    simpa only [Relabel.unmap] using eq

namespace Number
variable {A B : Type} [DecidableEq A] [DecidableEq B]
    {V X E Y : Type} [DecidableEq V] [DecidableEq E] [DecidableEq X] [DecidableEq Y]
    {G : Network V E} {H : Network X Y} {T : Finset V} {F : Finset E}
    (f : Relabel G H)

theorem parts_map (u : A ≃ B) (T : Finset A) (p : B → B) :
    parts (T.map u.toEmbedding) p = parts T (fun x => u.symm (p (u x))) := by
  have e : (T.map u.toEmbedding).image p =
      (T.image (fun x => u.symm (p (u x)))).map u.toEmbedding := by
    ext b
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨_,Finset.mem_image_of_mem _ ha,u.apply_symm_apply _⟩
    intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    simp only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩
  rw [parts,parts,e,Finset.card_map]

omit [DecidableEq V] [DecidableEq X] in
theorem spans_map (h : spans G F T) :
    spans H (F.map f.e.toEmbedding) (T.map f.v.toEmbedding) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
  exact f.walk (h a ha b hb)

omit [DecidableEq V] [DecidableEq X] in
theorem trees (h : Tree G T F) : Tree H (T.map f.v.toEmbedding) (F.map f.e.toEmbedding) := by
  refine ⟨spans_map f h.1, f.forest h.2.1,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨t,ht,p⟩ := h.2.2.1 i hi
    rw [Equiv.toEmbedding_apply,f.ends]
    exact ⟨f.v t,Finset.mem_map.mpr ⟨_,ht,rfl⟩,f.walk p⟩
  rw [Finset.card_map]
  intro n
  rw [h.2.2.2 n,Finset.map_empty]

omit [DecidableEq V] [DecidableEq X] in
theorem column {K : Finset V} (h : K ∈ columns G T) :
    K.map f.v.toEmbedding ∈ columns H (T.map f.v.toEmbedding) := by
  obtain ⟨u,k,A,x⟩ := (mem_columns ..).mp h
  exact (mem_columns ..).mpr ⟨Finset.map_subset_map.mpr u,by rwa [Finset.card_map],_,spans_map f x⟩

omit [DecidableEq V] [DecidableEq X] in
theorem columns_map (T : Finset V) :
    columns H (T.map f.v.toEmbedding) = (columns G T).map (setEmbedding f.v) := by
  ext K
  constructor
  · intro h
    have q := column f.inv h
    simp only [Relabel.inv,Relabel.unmap] at q
    exact Finset.mem_map.mpr ⟨_,q,Relabel.unmap f.v.symm _⟩
  intro h
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
  exact column f hj

theorem rows {x : Finset V → ℝ} (h : rowFeasible G T x) :
    rowFeasible H (T.map f.v.toEmbedding) (fun K => x (K.map f.v.symm.toEmbedding)) := by
  unfold rowFeasible
  rw [columns_map]
  constructor
  · intro K hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    change 0 ≤ x ((j.map f.v.toEmbedding).map f.v.symm.toEmbedding)
    rw [Relabel.unmap];exact h.1 _ hj
  intro π
  rw [parts_map,Finset.sum_map]
  apply le_trans (h.2 (fun x => f.v.symm (π (f.v x))))
  refine le_of_eq (Finset.sum_congr rfl fun K _ => ?_)
  change _ = x ((K.map f.v.toEmbedding).map f.v.symm.toEmbedding) *
    (↑(parts (K.map f.v.toEmbedding) π - 1:ℕ):ℝ)
  rw [Relabel.unmap,parts_map]

variable [Fintype E] [Fintype Y] {c : E → ℝ} {d : Y → ℝ}

omit [DecidableEq V] [DecidableEq X] in
theorem column_price (eq : ∀ i, d (f.e i)=c i)
    {K : Finset V} (h : K ∈ columns G T) :
    columnCost H d (K.map f.v.toEmbedding) = columnCost G c K := by
  obtain ⟨A,a,x,p⟩ := columnCost_spec G T c h
  obtain ⟨B,b,y,q⟩ := columnCost_spec H _ d (column f h)
  have l := q _ (spans_map f a)
  rw [f.bill eq,x] at l
  have z := spans_map f.inv b
  rw [show f.inv.v=f.v.symm by rfl,Relabel.unmap] at z
  have e : ∀ j, c (f.inv.e j) = d j := by
    intro j; rw [←eq,Relabel.inv,Equiv.apply_symm_apply]
  have k := p _ z
  rw [f.inv.bill e,y] at k
  exact le_antisymm l k

theorem values_map (eq : ∀ i, d (f.e i)=c i) :
    admissible G T c ⊆ admissible H (T.map f.v.toEmbedding) d := by
  rintro z ⟨x,h,rfl⟩
  refine ⟨_,rows f h,?_⟩
  rw [objective,objective,columns_map,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro K hK
  change x ((K.map f.v.toEmbedding).map f.v.symm.toEmbedding) *
    columnCost H d (K.map f.v.toEmbedding) = _
  rw [Relabel.unmap,column_price f eq hK]

theorem same_lp (eq : ∀ i, d (f.e i)=c i) :
    admissible H (T.map f.v.toEmbedding) d = admissible G T c := by
  have e : ∀ j, c (f.inv.e j) = d j := by
    intro j; rw [←eq,Relabel.inv,Equiv.apply_symm_apply]
  have r := values_map (T:=T.map f.v.toEmbedding) f.inv e
  rw [show f.inv.v=f.v.symm by rfl,Relabel.unmap] at r
  exact Set.Subset.antisymm r (values_map f eq)

omit [DecidableEq V] [DecidableEq X] [Fintype E] [Fintype Y] in
theorem same_costs (eq : ∀ i, d (f.e i)=c i) :
    costs H (T.map f.v.toEmbedding) d = costs G T c := by
  ext v
  constructor
  · rintro ⟨X,h,rfl⟩
    have z := spans_map f.inv h
    rw [show f.inv.v=f.v.symm by rfl,Relabel.unmap] at z
    exact ⟨_,z,f.inv.bill (fun j => by rw [←eq,Relabel.inv,Equiv.apply_symm_apply]) _⟩
  rintro ⟨X,h,rfl⟩
  exact ⟨_,spans_map f h,f.bill eq _⟩

theorem transfer (eq : ∀ i, d (f.e i)=c i) (h : Guaranteed G T c F) :
    Guaranteed H (T.map f.v.toEmbedding) d (F.map f.e.toEmbedding) := by
  refine ⟨trees f h.1,?_⟩
  unfold valLP
  rw [same_lp f eq,same_costs f eq,f.bill eq]
  exact h.2
end Number
end ST
