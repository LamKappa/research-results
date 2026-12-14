import ST.Extension
/-! Supplement for the binary total-vertex-count convention. Only
vertices present in an edge record or a terminal record are materialized.
The original edge table and all original numbers remain unchanged. -/
namespace ST.Sparse
open KSum BT BT.One Physical
variable (g : Wire.Instance)

def input : List Bool := Wire.natCodec.put g.1 ++ (Wire.dataCodec g.1).put g.2

def records := 1 + Bits.bitLength g.1 + g.2.1.length + (Wire.terminals g).length +
  InputSize.payloadK g

theorem length :
    (input g).length = 2*Bits.bitLength g.1 + 5*g.2.1.length + 2*(Wire.terminals g).length +
      6 + 2*InputSize.payloadK g := by
  have z := InputSize.component_length g
  rw [Wire.input] at z
  change (Wire.unary g.1 ++ (Wire.dataCodec g.1).put g.2).length = _ at z
  rw [List.length_append,Words.unary_length] at z
  rw [input,List.length_append,Wire.nat_length]
  omega

theorem size : records g ≤ (input g).length ∧ (input g).length ≤ 6*records g := by
  rw [records,length];omega

def mentions : List (Fin g.1) :=
  Wire.terminals g ++ ((Wire.edges g).map fun i => ((Wire.graph g).ends i).1) ++
    ((Wire.edges g).map fun i => ((Wire.graph g).ends i).2)

abbrev Support := ↥(mentions g).toFinset

instance encodeSupport : Enc (Support g) :=
  ⟨fun i => put i.val,fun _ _ e => Subtype.ext (Enc.inj e)⟩

def graph : Network (Support g) (Fin g.2.1.length) :=
  ⟨fun i => (⟨((Wire.graph g).ends i).1, List.mem_toFinset.mpr (List.mem_append.mpr
    (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)))))⟩,
    ⟨((Wire.graph g).ends i).2,List.mem_toFinset.mpr (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)))⟩)⟩

def ext : Extension (graph g) (Wire.graph g) :=
  ⟨⟨Subtype.val,fun _ _ h => Subtype.ext h⟩,fun _ => rfl⟩

def promote (l : List (Fin g.1)) (h : l ⊆ mentions g) : List (Support g) :=
  l.attach.map fun v => ⟨v.val,List.mem_toFinset.mpr (h v.property)⟩

theorem demote (l : List (Fin g.1)) (h : l⊆mentions g) :
    (promote g l h).map Subtype.val = l := by
  simp [promote,List.map_map,Function.comp_def]

theorem promote_enc (l : List (Fin g.1)) (h : l ⊆ mentions g) :
    put l = put (promote g l h) := by
  exact (congrArg put (demote g l h)).symm.trans (put_map
    (l:=promote g l h) (f:=Subtype.val) (fun _ _ => rfl))

theorem included : Wire.terminals g ⊆ mentions g :=
  fun _ h => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))

def system : Problem (Support g) (Fin g.2.1.length) :=
  ⟨graph g,Wire.edges g,Wire.price g,promote g (Wire.terminals g) (included g)⟩

theorem terminals : (system g).terms.map (ext g).put = (model g).terms := by
  let l := promote g (Wire.terminals g) (included g)
  have e : l.map Subtype.val = Wire.terminals g := demote .. 
  change l.toFinset.map (ext g).put = (Wire.terminals g).toFinset
  rw [←e]
  ext v
  simp only [Finset.mem_map,List.mem_toFinset,List.mem_map]
  rfl

theorem good : (system g).Good :=
  ⟨(model_good g).nn,(model_good g).all⟩

noncomputable def output : List Bool :=
  Words.framed Wire.natCodec.list (((system g).solve Alphabet).map (List.map Fin.val))

theorem supported :
    (∀ x : Support g, x ∈ promote g (mentions g) (List.Subset.refl _)) ∧
    Fintype.card (Support g) ≤ (Wire.terminals g).length + 2*g.2.1.length := by
  constructor
  · intro x
    have e := demote g (mentions g) (List.Subset.refl _)
    have h := List.mem_toFinset.mp x.property
    have hh := (congrArg (fun l => x.val∈l) e).mpr h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hh
    exact (show y=x by exact Subtype.ext eq) ▸ hy
  · unfold Support; rw [Fintype.card_coe]
    apply (List.toFinset_card_le _).trans
    simp only [mentions,List.length_append,List.length_map,Wire.edges,List.length_finRange]
    omega

theorem physical :
    ((system g).solve Alphabet=none ∧ ¬∃ F, spans (Wire.graph g) F (model g).terms) ∨
    ∃ l, (system g).solve Alphabet=some l ∧ l.Nodup ∧
      Guaranteed (Wire.graph g) (model g).terms (model g).price l.toFinset := by
  rw [←terminals]
  rcases Problem.algorithm (good g) with ⟨r,h⟩|⟨l,e,n,p⟩
  · exact .inl ⟨r,fun ⟨F,q⟩ => h ⟨F,(ext g).connects.mpr q⟩⟩
  exact .inr ⟨l,e,n,(ext g).transfer (good g).nonneg p⟩

theorem restored {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Network V E} {ts : List V} {w : E → ℚ}
    (f : Representation G ts w 1 1 1 g) :
    Returned G ts.toFinset (fun i => (w i:ℝ)) f.e (output g) := by
  have labels : (model g).terms = ts.toFinset.map f.v.toEmbedding := f.labels
  have val : ∀ j, (w (f.e.symm j):ℝ) = (model g).price j := by
    intro j;rw [←f.price,Equiv.apply_symm_apply];rfl
  rcases physical g with ⟨reject,no⟩|⟨l,yes,nd,h⟩
  · left
    rw [output,reject]
    refine ⟨rfl,?_⟩
    rintro ⟨F,k⟩
    exact no ⟨_,by rw [labels];exact Number.spans_map f.toRelabel k⟩
  right
  let L := l.map f.e.symm
  refine ⟨L,nd.map f.e.symm.injective,?_,?_⟩
  · rw [output,yes,Option.map_some,Words.framed]
    simp [L,List.map_map,Function.comp_def]
  have t := Number.transfer f.toRelabel.inv (c:=(model g).price) (d:=fun i => (w i:ℝ)) val h
  rw [labels,show f.toRelabel.inv.v=f.v.symm by rfl,Relabel.unmap] at t
  have m : L.toFinset = l.toFinset.map f.e.symm.toEmbedding := by
    ext i
    simp only [L,List.mem_toFinset,List.mem_map,Finset.mem_map,Equiv.toEmbedding_apply]
  rw [m]; exact t

end ST.Sparse
