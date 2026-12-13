import KSum.Tape

/-! Meaning of the public answer after decoding.
The computations below use the input and the printed natural edge IDs,
rational triples and terminal-label vectors. Rows are summed as a list,
even when their printed partitions coincide. Terminal IDs and physical
edge IDs are counted as sets. No unprinted levels or internal partition
functions occur in the public contract. -/

namespace KSum.Readback

abbrev Row := Wire.Fraction × List ℕ
abbrev Vertex (g : Wire.Instance) := Fin g.1
abbrev Edge (g : Wire.Instance) := Fin g.2.1.length

def names (g : Wire.Instance) := (Wire.terminals g).map Fin.val
def terminals (g : Wire.Instance) := (Wire.terminals g).toFinset
def k (g : Wire.Instance) := Wire.quota g
noncomputable def epsilon (g : Wire.Instance) : ℝ := (Wire.epsNum g : ℝ) / Wire.epsDen g
def prices (g : Wire.Instance) (e : Edge g) : ℝ := (Wire.price g e : ℝ)

/-- Read the first occurrence of a terminal ID. Fallback values for
missing labels matter only on malformed data or off the terminal set. -/
def lookup (x : ℕ) : List ℕ → List ℕ → ℕ
  | u :: us, v :: vs => if x = u then v else lookup x us vs
  | _, _ => x

def label (g : Wire.Instance) (r : Row) (x : ℕ) := lookup x (names g) r.2

def blockCount (g : Wire.Instance) (r : Row) (K : Finset ℕ) : ℕ :=
  (K.image (label g r)).card

def required (g : Wire.Instance) (r : Row) : ℕ :=
  blockCount g r (names g).toFinset - k g

def credit (g : Wire.Instance) (r : Row) (K : Finset ℕ) : ℕ :=
  min (required g r) (blockCount g r K - 1)

def mass (r : Row) : ℚ := Wire.interpret r.1

/-- Recompute the objective D; the supplied value field is not used. -/
def value (g : Wire.Instance) (A : Wire.Answer) : ℚ :=
  (A.2.2.map (fun r => mass r * (required g r : ℚ))).sum

/-- Left-hand side of the dual constraint for column K. -/
def load (g : Wire.Instance) (A : Wire.Answer) (K : Finset ℕ) : ℚ :=
  (A.2.2.map (fun r => mass r * (credit g r K : ℚ))).sum

/-- Translate the listed edge IDs into the actual physical edge type.
Round-trip of this list is part of the contract, ruling out dropped IDs. -/
def edges (g : Wire.Instance) (ids : List ℕ) : List (Edge g) :=
  ids.filterMap (fun i => if h : i < g.2.1.length then some ⟨i,h⟩ else none)

def bought (g : Wire.Instance) (A : Wire.Answer) := (edges g A.1).toFinset

def bill (g : Wire.Instance) (ids : List ℕ) : ℚ :=
  ∑ e ∈ (edges g ids).toFinset, Wire.price g e

def cost (g : Wire.Instance) (A : Wire.Answer) := bill g A.1

/-- Restrict the input terminals by a list of natural vertex IDs. -/
def select (g : Wire.Instance) (ids : List ℕ) : Finset (Vertex g) :=
  (terminals g).filter (fun v => v.val ∈ ids)

/-- One executable rational inequality. To test a column, supply
terminal IDs K and a physical support F that connects them. -/
def check (g : Wire.Instance) (A : Wire.Answer) (K F : List ℕ) : Bool :=
  decide (load g A K.toFinset ≤ bill g F)

def Canonical (f : Wire.Fraction) : Prop :=
  f = Wire.fraction (Wire.interpret f) ∧ f.1 = 0 ∧ 0 < f.2.2 ∧ 0 ≤ Wire.interpret f

/-- The vector is aligned with the full input list, including repeated
positions. Equal input IDs have equal printed labels. -/
structure RowOK (g : Wire.Instance) (r : Row) : Prop where
  canonical : Canonical r.1
  length : r.2.length = (names g).length
  bounded : ∀ i ∈ r.2, i < g.1
  aligned : (names g).map (label g r) = r.2
  repeated : ∀ i j : ℕ, (names g)[i]? = (names g)[j]? → r.2[i]? = r.2[j]?

def finer (g : Wire.Instance) (a b : Row) : Prop :=
  refines (names g).toFinset (label g a) (label g b)

section Data

variable (g : Wire.Instance)

theorem names_eq : (names g).toFinset = (terminals g).image Fin.val := by
  ext i
  simp [names, terminals]

theorem names_card : (names g).toFinset.card = (terminals g).card := by
  rw [names_eq, Finset.card_image_of_injective _ Fin.val_injective]

theorem select_eq (ids : List ℕ) (hs : ids.toFinset ⊆ (names g).toFinset) :
    (select g ids).image Fin.val = ids.toFinset := by
  ext i
  constructor
  · intro hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
  · intro hi
    have h := hs hi
    rw [names_eq] at h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,List.mem_toFinset.mp hi⟩,rfl⟩

theorem edges_roundtrip (F : List (Edge g)) : edges g (F.map Fin.val) = F := by
  induction F with
  | nil => rfl
  | cons i F ih => simp [edges, i.isLt] at ih ⊢

theorem bill_cast (ids : List ℕ) :
    (bill g ids : ℝ) = Physical.bill (prices g) (edges g ids).toFinset := by
  rw [bill, Rat.cast_sum]
  rfl

theorem cost_cast (A : Wire.Answer) :
    (cost g A : ℝ) = Physical.bill (prices g) (bought g A) := bill_cast g A.1

theorem cost_nonneg (A : Wire.Answer) : 0 ≤ cost g A := by
  unfold cost bill
  apply Finset.sum_nonneg
  intro e _
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem empty_rows (A : Wire.Answer) (h : A.2.2 = []) :
    value g A = 0 ∧ ∀ K, load g A K = 0 := by
  simp [value,load,h]

theorem small_column (A : Wire.Answer) (K : Finset ℕ) (hk : K.card ≤ 1) : load g A K = 0 := by
  have hz (r : Row) : credit g r K = 0 := by
    have hc : blockCount g r K ≤ 1 := Finset.card_image_le.trans hk
    simp [credit, Nat.sub_eq_zero_of_le hc]
  simp [load,hz]

end Data

section Serialization

variable (g : Wire.Instance) (F : List (Edge g)) (c : Cert.Chain (Vertex g))

def printRow (t : ℚ) : Row :=
  (Wire.fraction (c.mass t), ((Wire.terminals g).map (c.row t)).map Fin.val)

theorem rows_eq : (Wire.serialize g F c).2.2 = c.levels.map (printRow g c) := by
  simp only [Wire.serialize, Cert.Chain.records, List.map_map]
  rfl

private theorem lookup_map {n : ℕ} (xs : List (Fin n)) (p : Fin n → Fin n)
    {x : Fin n} (hx : x ∈ xs) :
    lookup x.val (xs.map Fin.val) ((xs.map p).map Fin.val) = (p x).val := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, lookup]
    by_cases he : x.val = y.val
    · rw [ite_eq_left he, Fin.ext he]
    · rw [ite_eq_right he]
      exact ih ((List.mem_cons.mp hx).resolve_left (fun h => he (congrArg Fin.val h)))

theorem label_print (t : ℚ) {x : Vertex g} (hx : x ∈ terminals g) :
    label g (printRow g c t) x.val = (c.row t x).val :=
  lookup_map _ _ (List.mem_toFinset.mp hx)

theorem mass_print (t : ℚ) : mass (printRow g c t) = c.mass t :=
  Wire.interpret_fraction _

theorem canonical_fraction (x : ℚ) (hx : 0 ≤ x) : Canonical (Wire.fraction x) := by
  rw [Canonical,Wire.interpret_fraction]
  have hnot := not_lt.mpr (Rat.num_nonneg.mpr hx)
  exact ⟨rfl,ite_eq_right hnot,x.den_pos,hx⟩

theorem row_print_ok (t : ℚ) (hx : 0 ≤ c.mass t) : RowOK g (printRow g c t) := by
  have align : (names g).map (label g (printRow g c t)) = (printRow g c t).2 := by
    rw [names, List.map_map]
    change _ = ((Wire.terminals g).map _).map _
    rw [List.map_map]
    exact List.map_congr_left fun v hv => label_print g c t (List.mem_toFinset.mpr hv)
  refine ⟨canonical_fraction _ hx, ?_, ?_, align, ?_⟩
  · rw [← align, List.length_map]
  · intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact a.isLt
  · intro i j h
    rw [← align, List.getElem?_map, List.getElem?_map, h]

theorem chain_print (hc : c.isChain (terminals g) (k g)) :
    (Wire.serialize g F c).2.2.Pairwise (finer g) := by
  rw [rows_eq, List.pairwise_map]
  apply hc.2.2.1.imp
  intro t u htu i hi j hj he
  rw [names_eq] at hi hj
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
  rw [label_print g c t hx, label_print g c t hy] at he
  rw [label_print g c u hx, label_print g c u hy]
  exact congrArg Fin.val (hc.2.2.2 t u htu _ hx _ hy (Fin.ext he))

theorem count_print (t : ℚ) {K : Finset (Vertex g)} (hk : K ⊆ terminals g) :
    blockCount g (printRow g c t) (K.image Fin.val) = parts K (c.row t) := by
  have he : (K.image Fin.val).image (label g (printRow g c t)) =
      (K.image (c.row t)).image Fin.val := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr (fun _ hx => label_print _ _ _ (hk hx))
  rw [blockCount, he, Finset.card_image_of_injective _ Fin.val_injective]
  rfl

theorem required_print (t : ℚ) :
    required g (printRow g c t) = demand (terminals g) (k g) (c.row t) := by
  rw [required,names_eq,count_print g c t Finset.Subset.rfl]
  rfl

theorem credit_print (t : ℚ) {K : Finset (Vertex g)} (hk : K ⊆ terminals g) :
    credit g (printRow g c t) (K.image Fin.val) =
      contribution (terminals g) (k g) (c.row t) K := by
  rw [credit,required_print,count_print _ _ _ hk]
  rfl

theorem value_print (hn : c.levels.Nodup) :
    value g (Wire.serialize g F c) = c.valueQ (terminals g) (k g) := by
  rw [value, rows_eq, List.map_map, Cert.Chain.valueQ, List.sum_toFinset _ hn]
  simp only [Function.comp_def,mass_print,required_print]

theorem load_print (hn : c.levels.Nodup) {K : Finset (Vertex g)} (hk : K ⊆ terminals g) :
    (load g (Wire.serialize g F c) (K.image Fin.val) : ℝ) =
      ∑ t ∈ c.levels.toFinset, (c.mass t : ℝ) *
        (contribution (terminals g) (k g) (c.row t) K : ℝ) := by
  rw [load, rows_eq, List.map_map, Rat.cast_list_sum, List.map_map, List.sum_toFinset _ hn]
  simp only [Function.comp_def,mass_print,credit_print _ _ _ hk,Rat.cast_mul,Rat.cast_natCast]

end Serialization

section Partitions

/-- A row index is a position in the decoded answer, not a distinct
label vector. Equal rows therefore contribute with multiplicity. -/
abbrev Index (A : Wire.Answer) := Fin A.2.2.length

def partition (g : Wire.Instance) (A : Wire.Answer) (i : Index A) (v : Vertex g) : Vertex g :=
  let j := label g (A.2.2.get i) v.val
  if h : j < g.1 then ⟨j,h⟩ else v

def weight (A : Wire.Answer) (i : Index A) : ℚ := mass (A.2.2.get i)

variable {g : Wire.Instance} {A : Wire.Answer}
    (hr : ∀ r ∈ A.2.2, RowOK g r)

include hr

theorem partition_val (i : Index A) {x : Vertex g} (hx : x ∈ terminals g) :
    (partition g A i x).val = label g (A.2.2.get i) x.val := by
  have hrow := hr _ (List.get_mem _ i)
  have hm : x.val ∈ names g := List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩
  have hl : label g (A.2.2.get i) x.val ∈ (A.2.2.get i).2 := by
    rw [← hrow.aligned]
    exact List.mem_map_of_mem hm
  simp only [partition, dite_eq_left (hrow.bounded _ hl)]

theorem blocks_eq (i : Index A) {K : Finset (Vertex g)} (hk : K ⊆ terminals g) :
    blockCount g (A.2.2.get i) (K.image Fin.val) = parts K (partition g A i) := by
  have he : (K.image Fin.val).image (label g (A.2.2.get i)) =
      (K.image (partition g A i)).image Fin.val := by
    rw [Finset.image_image,Finset.image_image]
    exact Finset.image_congr (fun _ hx => (partition_val hr i (hk hx)).symm)
  rw [blockCount,he,Finset.card_image_of_injective _ Fin.val_injective]
  rfl

theorem required_eq (i : Index A) :
    required g (A.2.2.get i) = demand (terminals g) (k g) (partition g A i) := by
  rw [required,names_eq,blocks_eq hr i Finset.Subset.rfl]
  rfl

theorem credit_eq (i : Index A) {K : Finset (Vertex g)} (hk : K ⊆ terminals g) :
    credit g (A.2.2.get i) (K.image Fin.val) =
      contribution (terminals g) (k g) (partition g A i) K := by
  rw [credit,required_eq hr,blocks_eq hr i hk]
  rfl

theorem partition_chain (hc : A.2.2.Pairwise (finer g)) {i j : Index A} (hij : i ≤ j) :
    refines (terminals g) (partition g A i) (partition g A j) := by
  rcases hij.eq_or_lt with rfl | hij
  · exact fun _ _ _ _ => id
  have h := (List.pairwise_iff_get.mp hc) _ _ hij
  intro x hx y hy hxy
  have hnx : x.val ∈ (names g).toFinset := by
    rw [names_eq]
    exact Finset.mem_image_of_mem _ hx
  have hny : y.val ∈ (names g).toFinset := by
    rw [names_eq]
    exact Finset.mem_image_of_mem _ hy
  apply Fin.ext
  rw [partition_val hr j hx,partition_val hr j hy]
  apply h _ hnx _ hny
  rw [← partition_val hr i hx, ← partition_val hr i hy,hxy]

omit hr in
private theorem sum_rows (rs : List Row) (f : Row → ℚ) :
    ((rs.map f).sum : ℝ) = ∑ i : Fin rs.length, (f (rs.get i) : ℝ) := by
  have he : rs.map f = List.ofFn (f ∘ rs.get) := by
    rw [← List.map_ofFn,List.ofFn_get]
  rw [he,List.sum_ofFn,Rat.cast_sum]
  rfl

theorem value_dual :
    (value g A : ℝ) = dualValue (terminals g) (k g) Finset.univ (partition g A)
      (fun i => (weight A i : ℝ)) := by
  rw [value, sum_rows, dualValue]
  apply Finset.sum_congr rfl
  intro i _
  rw [Rat.cast_mul,Rat.cast_natCast,required_eq hr i]
  rfl

theorem load_dual {K : Finset (Vertex g)} (hk : K ⊆ terminals g) :
    (load g A (K.image Fin.val) : ℝ) =
      ∑ i : Index A, (weight A i : ℝ) *
        (contribution (terminals g) (k g) (partition g A i) K : ℝ) := by
  rw [load,sum_rows]
  apply Finset.sum_congr rfl
  intro i _
  rw [Rat.cast_mul,Rat.cast_natCast,credit_eq hr i hk]
  rfl

theorem value_nonneg : 0 ≤ value g A := by
  unfold value
  apply List.sum_nonneg
  intro v hv
  obtain ⟨r,hrow,rfl⟩ := List.mem_map.mp hv
  exact mul_nonneg (hr r hrow).canonical.2.2.2 (Nat.cast_nonneg _)

end Partitions

/-- All connected columns, with their true original-graph optimum. -/
def ColumnLimits (g : Wire.Instance) (A : Wire.Answer) : Prop :=
  ∀ K ∈ columns (Wire.graph g) (terminals g),
    (load g A (K.image Fin.val) : ℝ) ≤ columnCost (Wire.graph g) (prices g) K

/-- Pointwise inequalities using only lists of natural IDs and rational
arithmetic. For valid physical IDs, edges returns each original ID in order.
Repeated IDs are billed once. The test is only claimed for spanning supports. -/
def ListLimits (g : Wire.Instance) (A : Wire.Answer) : Prop :=
  ∀ K F : List ℕ, K.toFinset ⊆ (names g).toFinset →
    spans (Wire.graph g) (edges g F).toFinset (select g K) → check g A K F = true

theorem list_limits_iff (g : Wire.Instance) (A : Wire.Answer) :
    ListLimits g A ↔ ColumnLimits g A := by
  constructor
  · intro hel K hk
    obtain ⟨hs,_,_⟩ := (mem_columns _ _).mp hk
    obtain ⟨D,hd,he,_⟩ := columnCost_spec _ _ (prices g) hk
    let ids := (K.image Fin.val).toList
    have hi : ids.toFinset = K.image Fin.val := Finset.toList_toFinset _
    have hin : ids.toFinset ⊆ (names g).toFinset := by
      rw [hi,names_eq]
      exact Finset.image_mono Fin.val hs
    have hsel : select g ids = K := by
      ext x
      rw [select,Finset.mem_filter,← List.mem_toFinset,hi]
      constructor
      · rintro ⟨_,hx⟩
        obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hx
        exact Fin.ext heq ▸ hy
      · exact fun hx => ⟨hs hx,Finset.mem_image_of_mem _ hx⟩
    let js := D.toList.map Fin.val
    have hj : (edges g js).toFinset = D := by
      rw [show js = _ from rfl,edges_roundtrip,Finset.toList_toFinset]
    have htest := hel ids js hin (by rw [hj,hsel]; exact hd)
    have hq : load g A ids.toFinset ≤ bill g js := of_decide_eq_true htest
    have hreal := (Rat.cast_le (K := ℝ)).mpr hq
    rw [hi,bill_cast,hj,he] at hreal
    exact hreal
  · intro hc K F hk hspan
    rw [check,decide_eq_true_eq]
    let P := select g K
    have him : P.image Fin.val = K.toFinset := select_eq _ _ hk
    by_cases hn : 2 ≤ P.card
    · have hcol : P ∈ columns (Wire.graph g) (terminals g) :=
        (mem_columns _ _).mpr ⟨Finset.filter_subset _ _,hn,_,hspan⟩
      obtain ⟨_,_,_,hle⟩ := columnCost_spec _ _ (prices g) hcol
      apply (Rat.cast_le (K := ℝ)).mp
      rw [bill_cast,← him]
      exact (hc P hcol).trans (hle _ hspan)
    · have hsmall : K.toFinset.card ≤ 1 := by
        rw [← him,Finset.card_image_of_injective _ Fin.val_injective]
        omega
      rw [small_column _ _ _ hsmall]
      exact Finset.sum_nonneg (f := Wire.price g)
        (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- All fields are defined on the decoded answer and the original
instance. The printed rational D is required to agree with recomputation. -/
structure Verified (g : Wire.Instance) (A : Wire.Answer) : Prop where
  ids : (edges g A.1).map Fin.val = A.1
  indices : ∀ i ∈ A.1, i < g.2.1.length
  distinct : A.1.Nodup
  forest : Physical.Forest (Wire.graph g) (bought g A)
  quota : Physical.Quota (Wire.graph g) (bought g A) (terminals g) (k g)
  minimal : ∀ X ⊆ bought g A, ∀ q ≤ k g,
    Physical.Quota (Wire.graph g) X (terminals g) q → X = bought g A
  rowCount : A.2.2.length ≤ (names g).toFinset.card - k g
  rows : ∀ r ∈ A.2.2, RowOK g r
  chain : A.2.2.Pairwise (finer g)
  printed : A.2.1 = Wire.fraction (value g A)
  nonnegative : 0 ≤ value g A
  limits : ColumnLimits g A
  lower : (value g A : ℝ) ≤ lp (Wire.graph g) (terminals g) (k g) (prices g)
  upper : (cost g A : ℝ) ≤ (Real.log 4 + epsilon g) * (value g A : ℝ)

section Guarantees
variable {g : Wire.Instance} {A : Wire.Answer} (ha : Verified g A)
include ha

theorem Verified.printed_value : Wire.interpret A.2.1 = value g A := by
  rw [ha.printed,Wire.interpret_fraction]

theorem Verified.value_canonical : Canonical A.2.1 := by
  rw [ha.printed]
  exact canonical_fraction _ ha.nonnegative

theorem Verified.list_limits : ListLimits g A := (list_limits_iff _ _).mpr ha.limits

theorem Verified.chain_rows {i j : Index A} (h : i ≤ j) :
    refines (terminals g) (partition g A i) (partition g A j) :=
  partition_chain ha.rows ha.chain h

theorem Verified.dual :
    KSum.dual (Wire.graph g) (terminals g) (k g) (prices g)
      Finset.univ (partition g A) (fun i => (weight A i : ℝ)) := by
  constructor
  · intro i _
    exact Rat.cast_nonneg.mpr (ha.rows _ (List.get_mem _ i)).canonical.2.2.2
  · intro K hk
    rw [← load_dual ha.rows ((mem_columns _ _).mp hk).1]
    exact ha.limits _ hk

theorem Verified.cost_sandwich (F : Finset (Edge g)) (hf : Physical.Forest (Wire.graph g) F)
    (hq : Physical.Quota (Wire.graph g) F (terminals g) (k g)) :
    (value g A : ℝ) ≤ Physical.bill (prices g) F ∧
      (cost g A : ℝ) ≤ (Real.log 4 + epsilon g) * Physical.bill (prices g) F := by
  have hp (e : Edge g) : 0 ≤ prices g e :=
    Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hl := ha.lower.trans (lp_le_forest _ _ _ _ hp F hf hq)
  have he : 0 ≤ epsilon g := by unfold epsilon; positivity
  exact ⟨hl,ha.upper.trans (mul_le_mul_of_nonneg_left hl (add_nonneg log_four_bounds.1 he))⟩

theorem Verified.zero_iff : value g A = 0 ↔ cost g A = 0 := by
  constructor
  · intro hv
    have ht := ha.upper
    rw [hv,Rat.cast_zero,mul_zero] at ht
    exact le_antisymm (by exact_mod_cast ht) (cost_nonneg _ _)
  · intro hc
    have ht := (ha.cost_sandwich _ ha.forest ha.quota).1
    rw [← cost_cast,hc,Rat.cast_zero] at ht
    exact le_antisymm (by exact_mod_cast ht) ha.nonnegative

theorem Verified.empty (hempty : A.2.2 = []) :
    value g A = 0 ∧ cost g A = 0 ∧ ∀ K, load g A K = 0 :=
  ⟨(empty_rows g A hempty).1,ha.zero_iff.mp (empty_rows g A hempty).1,
    (empty_rows g A hempty).2⟩

theorem Verified.full (hfull : k g = (terminals g).card) :
    A.1 = [] ∧ A.2.2 = [] ∧ value g A = 0 ∧ cost g A = 0 := by
  have hlen := ha.rowCount
  rw [names_card,hfull,Nat.sub_self] at hlen
  have hrows := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  have hzero := (Physical.full_quota_zero (Wire.graph g) (terminals g) (prices g)).2.1
  have hs := ha.minimal ∅ (Finset.empty_subset _) _ hfull.ge hzero
  have he : edges g A.1 = [] := (List.toFinset_eq_empty_iff _).mp hs.symm
  have hid := ha.ids.symm.trans (by rw [he,List.map_nil])
  exact ⟨hid,hrows,(ha.empty hrows).1,(ha.empty hrows).2.1⟩

end Guarantees

/-- Bridge to the typed proof. The certificate used internally is
eliminated in K1_data and decoded below. -/
theorem serialize_verified (g : Wire.Instance) (F : List (Edge g)) (c : Cert.Chain (Vertex g))
    (hc : Correct (Wire.graph g) (Wire.price g) (terminals g) (k g) (epsilon g) F c) :
    Verified g (Wire.serialize g F c) := by
  let A := Wire.serialize g F c
  have he : edges g A.1 = F := edges_roundtrip g F
  have hb : bought g A = F.toFinset := congrArg List.toFinset he
  have hv : value g A = c.valueQ (terminals g) (k g) := value_print g F c hc.chain.1
  have hr : ∀ r ∈ A.2.2, RowOK g r := by
    intro r hmem
    rw [show A = _ from rfl,rows_eq] at hmem
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hmem
    exact row_print_ok _ _ _ ((Rat.cast_nonneg (K := ℝ)).mp
      (hc.feasible.1 t (List.mem_toFinset.mpr ht)))
  change Verified g A
  refine ⟨?_,?_,hc.nodup.map Fin.val_injective,?_,?_,?_,?_,hr,chain_print g F c hc.chain,
    ?_,value_nonneg hr,?_,?_,?_⟩
  · rw [he]
    rfl
  · intro i hi
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hi
    exact e.isLt
  · rw [hb]
    exact hc.forest
  · rw [hb]
    exact hc.quota
  · rw [hb]
    exact hc.minimal
  · rw [names_card,show A = _ from rfl,rows_eq,List.length_map]
    exact hc.chain.2.1
  · rw [hv]
    rfl
  · intro K hk
    rw [show A = _ from rfl,load_print g F c hc.chain.1 ((mem_columns _ _).mp hk).1]
    exact hc.feasible.2 K hk
  · rw [hv]
    exact hc.lower
  · rw [cost_cast,hb,hv]
    exact hc.upper

def impossible (g : Wire.Instance) : Prop :=
  ¬ ∃ F, Physical.Forest (Wire.graph g) F ∧
    Physical.Quota (Wire.graph g) F (terminals g) (k g)

/-- An actual public tape is either rejection with no feasible physical
forest or success with one fully decoded and verified raw answer. -/
theorem K1_data (g : Wire.Instance) (hw : Wire.wellFormed g) :
    (Wire.machine (Wire.input.put g) = [false] ∧ impossible g) ∨
    ∃ (payload : Wire.Tape) (A : Wire.Answer),
      Wire.machine (Wire.input.put g) = true :: payload ∧
      Wire.answerCodec.get payload = some (A,[]) ∧ Verified g A := by
  rcases Wire.K1_tape g hw with hf | ⟨F,c,payload,hm,hd,hc,_⟩
  · exact Or.inl hf
  · exact Or.inr ⟨payload,_,hm,hd,serialize_verified g F c hc⟩

/-- The exact data obtained by decoding the success payload carry the
contract. No inverse witness for serialize is requested. -/
theorem decoded {g : Wire.Instance} (hw : Wire.wellFormed g)
    {payload rest : Wire.Tape} {A : Wire.Answer}
    (hm : Wire.machine (Wire.input.put g) = true :: payload)
    (hd : Wire.answerCodec.get payload = some (A,rest)) :
    rest = [] ∧ Verified g A := by
  rcases K1_data g hw with ⟨hfalse,_⟩ | ⟨p,B,hp,hB,hv⟩
  · rw [hm] at hfalse
    cases hfalse
  rw [hm] at hp
  obtain ⟨_,rfl⟩ := List.cons.inj hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hB))
  exact ⟨rfl,hv⟩

theorem rejected_iff {g : Wire.Instance} (hw : Wire.wellFormed g) :
    Wire.machine (Wire.input.put g) = [false] ↔ impossible g := by
  rcases K1_data g hw with ⟨hm,hi⟩ | ⟨p,A,hm,_,ha⟩
  · exact ⟨fun _ => hi,fun _ => hm⟩
  · constructor
    · intro h
      rw [hm] at h
      cases h
    · exact fun h => (h ⟨_,ha.forest,ha.quota⟩).elim

/-- Positive support can be empty even when zero-mass rows were
serialized. Keep the list order and multiplicity. -/
def support (A : Wire.Answer) := A.2.2.filter (fun r => decide (0 < mass r))

private theorem sum_zero (rs : List Row) (f : Row → ℚ) (hz : ∀ r ∈ rs, mass r = 0) :
    (rs.map (fun r => mass r * f r)).sum = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,List.sum_cons,hz r List.mem_cons_self,zero_mul,zero_add]
    exact ih (fun u hu => hz u (List.mem_cons_of_mem _ hu))

theorem Verified.support_empty {g : Wire.Instance} {A : Wire.Answer} (ha : Verified g A)
    (hs : support A = []) :
    value g A = 0 ∧ cost g A = 0 ∧ ∀ K, load g A K = 0 := by
  have hz (r : Row) (hr : r ∈ A.2.2) : mass r = 0 := by
    apply le_antisymm _ (ha.rows _ hr).canonical.2.2.2
    apply le_of_not_gt
    intro hp
    have hm : r ∈ support A := List.mem_filter.mpr ⟨hr,decide_eq_true hp⟩
    rw [hs] at hm
    exact List.not_mem_nil hm
  have hd : value g A = 0 := sum_zero _ (fun r => (required g r : ℚ)) hz
  exact ⟨hd,ha.zero_iff.mp hd,fun K => sum_zero _ (fun r => (credit g r K : ℚ)) hz⟩

theorem Verified.optimal {g : Wire.Instance} {A : Wire.Answer} (ha : Verified g A)
    {opt : Finset (Edge g)}
    (ho : Physical.Optimal (Wire.graph g) (terminals g) (k g) (prices g) opt) :
    (value g A : ℝ) ≤ lp (Wire.graph g) (terminals g) (k g) (prices g) ∧
    lp (Wire.graph g) (terminals g) (k g) (prices g) ≤ Physical.bill (prices g) opt ∧
    Physical.bill (prices g) opt ≤ (cost g A : ℝ) ∧
    (cost g A : ℝ) ≤ (Real.log 4 + epsilon g) * Physical.bill (prices g) opt := by
  have hp (e : Edge g) : 0 ≤ prices g e :=
    Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact ⟨ha.lower, lp_le_forest _ _ _ _ hp opt ho.1 ho.2.1,
    (ho.2.2 _ ha.forest ha.quota).trans_eq (cost_cast g A).symm,
    (ha.cost_sandwich _ ho.1 ho.2.1).2⟩

/-- Decode a success bit and require exhaustion of its payload. The
correctness theorems refer to actual machine outputs on well-formed inputs. -/
def read : Wire.Tape → Option Wire.Answer
  | true :: payload =>
    match Wire.answerCodec.get payload with
    | some (A,[]) => some A
    | _ => none
  | _ => none

/-- End-to-end contract using only the input and decoded wire data. -/
theorem K1_readback (g : Wire.Instance) (hw : Wire.wellFormed g) :
    match read (Wire.machine (Wire.input.put g)) with
    | none => impossible g
    | some A => Verified g A := by
  rcases K1_data g hw with ⟨hm,hi⟩ | ⟨payload,A,hm,hd,hv⟩
  · rw [hm]
    exact hi
  · rw [hm, read, hd]
    exact hv

theorem of_read {g : Wire.Instance} (hw : Wire.wellFormed g) {A : Wire.Answer}
    (h : read (Wire.machine (Wire.input.put g)) = some A) : Verified g A := by
  have hv := K1_readback g hw
  rw [h] at hv
  exact hv

end KSum.Readback
