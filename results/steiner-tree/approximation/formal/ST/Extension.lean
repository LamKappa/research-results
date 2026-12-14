import ST.Driver
/-! Adding isolated nonterminals does not change the physical guarantee.
The vertex map can be a proper embedding; edge identifiers stay put. -/
namespace ST
open KSum Physical

structure Extension {V X E : Type} (G : Network V E) (H : Network X E) where
  put : V ↪ X
  ends : ∀ e, H.ends e = (put (G.ends e).1,put (G.ends e).2)

namespace Extension
variable {V X E : Type} [DecidableEq E] {G : Network V E} {H : Network X E}
    {F : Finset E} {T : Finset V} {c : E → ℝ} (a : Extension G H)

theorem walk {x y : V} :
    Reach H F (a.put x) (a.put y) ↔ Reach G F x y := by
  constructor
  · intro h
    let inst : Nonempty V := ⟨x⟩
    let inv := Function.invFun a.put
    have l (v) : inv (a.put v)=v := Function.leftInverse_invFun a.put.injective v
    have k : Reach G F (inv (a.put x)) (inv (a.put y)) := by
      apply route_map inv _ h
      intro i hi
      rw [a.ends];simp only [l]
      exact step hi
    rwa [l,l] at k
  intro h
  apply route_map a.put _ h
  intro i hi
  have e := step (G:=H) hi
  rw [a.ends] at e
  exact e

theorem connects : spans G F T ↔ spans H F (T.map a.put) := by
  constructor
  · intro h x hx y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hy
    exact a.walk.mpr (h p hp q hq)
  exact fun h x hx y hy => a.walk.mp (h _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
    _ (Finset.mem_map.mpr ⟨y,hy,rfl⟩))

theorem tree (h : Tree G T F) : Tree H (T.map a.put) F := by
  refine ⟨a.connects.mp h.1,?_,?_,by rw [Finset.card_map];exact h.2.2.2⟩
  · intro i hi r
    rw [a.ends] at r
    exact h.2.1 _ hi (a.walk.mp r)
  intro i hi
  obtain ⟨x,hx,r⟩ := h.2.2.1 _ hi
  rw [a.ends]
  exact ⟨_,Finset.mem_map.mpr ⟨x,hx,rfl⟩,a.walk.mpr r⟩

def liftSet (f : V ↪ X) : Finset V ↪ Finset X :=
  ⟨fun B => B.map f,by
    intro A B h
    have z : A.map f=B.map f := h
    exact Finset.Subset.antisymm (Finset.map_subset_map.mp z.le) (Finset.map_subset_map.mp z.ge)⟩

theorem column {K} (u : K∈columns G T) : K.map a.put∈columns H (T.map a.put) := by
  obtain ⟨h,j,x,p⟩ := (mem_columns ..).mp u
  exact (mem_columns ..).mpr ⟨Finset.map_subset_map.mpr h,by rwa [Finset.card_map],x,a.connects.mp p⟩

theorem mapped (T : Finset V) :
    columns H (T.map a.put) = (columns G T).map (liftSet a.put) := by
  classical
  ext K
  constructor
  · intro h
    obtain ⟨s,b,F,k⟩ := (mem_columns ..).mp h
    let A := T.filter (fun v => a.put v ∈ K)
    have e : A.map a.put=K := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hi).2
      intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (s hx)
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    rw [←e,Finset.card_map] at b
    rw [←e] at k
    exact Finset.mem_map.mpr ⟨A,(mem_columns ..).mpr
      ⟨Finset.filter_subset ..,b,F,a.connects.mpr k⟩,e⟩
  intro h
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
  exact a.column hq

variable [DecidableEq V] [DecidableEq X]

omit [DecidableEq E] in
theorem paint (π : V → V) : ∃ q : X → X, ∀ K : Finset V, parts (K.map a.put) q = parts K π := by
  classical
  let q : X → X := fun v => if h : ∃ x, a.put x=v then a.put (π h.choose) else v
  have eq (i) : q (a.put i)=a.put (π i) := by
    have k : ∃ x, a.put x=a.put i := ⟨i,rfl⟩
    unfold q
    rw [dite_eq_left k,a.put.injective k.choose_spec]
  refine ⟨q,fun K => ?_⟩
  have e : (K.map a.put).image q = (K.image π).map a.put := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_map.mpr ⟨_,Finset.mem_image_of_mem _ hi,(eq i).symm⟩
    intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_,Finset.mem_map.mpr ⟨i,hi,rfl⟩,eq i⟩
  rw [parts,parts,e,Finset.card_map]

theorem pull {x : Finset X → ℝ} (h : rowFeasible H (T.map a.put) x) :
    rowFeasible G T (fun K => x (K.map a.put)) := by
  refine ⟨fun _ u => h.1 _ (a.column u),?_⟩
  intro π
  obtain ⟨q,partsEq⟩ := a.paint π
  have l := h.2 q
  rw [partsEq,a.mapped,Finset.sum_map] at l
  apply l.trans
  refine le_of_eq (Finset.sum_congr rfl fun K _ => ?_)
  change x (K.map a.put) * (↑(parts (K.map a.put) q-1:ℕ):ℝ) = _
  rw [partsEq]

variable [Fintype E]
omit [DecidableEq V] [DecidableEq X] in
theorem columnCost_eq {K} (c : E → ℝ) (h : K∈columns G T) :
    columnCost H c (K.map a.put) = columnCost G c K := by
  obtain ⟨A,m,x,f⟩ := columnCost_spec G T c h
  obtain ⟨B,n,y,k⟩ := columnCost_spec H _ c (a.column h)
  exact le_antisymm ((k _ (a.connects.mp m)).trans x.le) ((f _ (a.connects.mpr n)).trans y.le)

theorem transfer (p : ∀ i, 0≤c i) (h : Guaranteed G T c F) :
    Guaranteed H (T.map a.put) c F := by
  have good := a.tree h.1
  by_cases small : T.card≤1
  · rw [(tree_small small).mp h.1]
    exact small_guarantee p (by rwa [Finset.card_map])
  apply finalize p good
  have nt := Finset.card_pos.mp (show 0<(T.map a.put).card by rw [Finset.card_map];omega)
  have feasible : ∃ L, Forest H L ∧ Quota H L (T.map a.put) 1 :=
    ⟨F,good.2.1,(quota_one nt).mpr good.1⟩
  obtain ⟨x,hx,price⟩ := (lp_minimum H _ 1 c p feasible).1
  have t := per_vector h _ (a.pull (uncap.mpr hx))
  have eq : objective H (T.map a.put) c x = objective G T c (fun K => x (K.map a.put)) := by
    rw [objective,objective,a.mapped,Finset.sum_map]
    refine Finset.sum_congr rfl fun K hK => ?_
    change x (K.map a.put) * columnCost H c (K.map a.put) = _
    rw [a.columnCost_eq c hK]
  rw [←price,eq];exact t
end Extension
end ST
