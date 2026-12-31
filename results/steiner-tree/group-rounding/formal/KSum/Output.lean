import KSum.Readback
import KSum.Partition

/- The tape uses numbered vertices and distinct numbered edge records.
   These conventions represent any finite graph, including loops and
   parallel physical IDs. Numberings are input conventions, not decisions
   about the terminal partition. -/
namespace KSum

structure Relabel {V E X Y : Type} (G : Network V E)
    (H : Network X Y) where
  v : V ≃ X
  e : E ≃ Y
  ends : ∀ a, H.ends (e a) = (v (G.ends a).1,v (G.ends a).2)

namespace Relabel

variable {V E X Y : Type} {G : Network V E} {H : Network X Y}
    (f : Relabel G H)

def inv : Relabel H G where
  v := f.v.symm
  e := f.e.symm
  ends := by
    intro b
    obtain ⟨a,rfl⟩ := f.e.surjective b
    simp only [f.ends,Equiv.symm_apply_apply]

theorem unmap {A B : Type} (e : A ≃ B) (s : Finset A) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  classical
  ext a
  simp

variable [DecidableEq E] [DecidableEq Y]

theorem walk {S : Finset E} {u w : V} (h : Physical.Reach G S u w) :
    Physical.Reach H (S.map f.e.toEmbedding) (f.v u) (f.v w) := by
  induction h with
  | refl => exact .refl
  | tail _ ha ih =>
    obtain ⟨a,h₁,h₂⟩ := ha
    refine .tail ih ⟨f.e a,?_,?_⟩
    · have hm : a ∈ S := by simpa [Physical.active] using h₁
      have ht : f.e a ∈ S.map f.e.toEmbedding := Finset.mem_map.mpr ⟨a,hm,rfl⟩
      simpa only [Physical.active,decide_eq_true_eq] using ht
    · rw [f.ends]
      rcases h₂ with e | e
      · exact Or.inl (by rw [e])
      · exact Or.inr (by rw [e])

theorem walk_iff {S : Finset E} {u w : V} :
    Physical.Reach H (S.map f.e.toEmbedding) (f.v u) (f.v w) ↔ Physical.Reach G S u w := by
  refine ⟨fun h => ?_,f.walk⟩
  have a := f.inv.walk h
  simp only [inv,unmap,Equiv.symm_apply_apply] at a
  exact a

theorem forest {S : Finset E} (hs : Physical.Forest G S) :
    Physical.Forest H (S.map f.e.toEmbedding) := by
  intro i hi h
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
  rw [← Finset.map_erase,Equiv.toEmbedding_apply,f.ends] at h
  exact hs a ha (f.walk_iff.mp h)

theorem quota {S : Finset E} {T : Finset V} {k : ℕ} (hs : Physical.Quota G S T k) :
    Physical.Quota H (S.map f.e.toEmbedding) (T.map f.v.toEmbedding) k := by
  obtain ⟨R,hR,hr⟩ := hs
  refine ⟨R.map f.v.toEmbedding,⟨Finset.map_subset_map.mpr hR.subset,?_,?_⟩,
    (Finset.card_map _).trans hr⟩
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨r,hr,hq⟩ := hR.covers a ha
    exact ⟨f.v r,Finset.mem_map.mpr ⟨r,hr,rfl⟩,f.walk hq⟩
  · intro i hi j hj h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
    exact congrArg f.v (hR.separate a ha b hb (f.walk_iff.mp h))

omit [DecidableEq E] [DecidableEq Y] in
theorem bill {p : E → ℝ} {q : Y → ℝ} (hc : ∀ i, q (f.e i) = p i) (S : Finset E) :
    Physical.bill q (S.map f.e.toEmbedding) = Physical.bill p S := by
  rw [Physical.bill,Physical.bill,Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => hc i

end Relabel

/-- Binary inputs of a given graph, up to public vertex and edge IDs. -/
structure Representation {V E : Type} (G : Network V E)
    (ts : List V) (p : E → ℚ) (k a b : ℕ) (g : Wire.Instance)
    extends Relabel G (Wire.graph g) where
  terminals : Wire.terminals g = ts.map v
  price : ∀ i, Wire.price g (e i) = p i
  numbers : Wire.quota g = k ∧ Wire.epsNum g = a ∧ Wire.epsDen g = b

namespace Representation
variable {V E : Type}
variable (G : Network V E) (ts : List V) (p : E → ℚ) (k a b : ℕ)
variable {n m : ℕ} (u : V ≃ Fin n) (d : E ≃ Fin m)

def arc (i : Fin m) : Wire.Arc n :=
  let a := d.symm i
  ((u (G.ends a).1,u (G.ends a).2),(p a).num.natAbs,(p a).den)

def encode : Wire.Instance :=
  ⟨n, List.ofFn (arc G p u d), ts.map u, k,a,b⟩

def number : E ≃ Fin (List.ofFn (arc G p u d)).length :=
  d.trans (finCongr List.length_ofFn.symm)

theorem record (i : E) :
    (List.ofFn (arc G p u d)).get (number G p u d i) =
      ((u (G.ends i).1,u (G.ends i).2),(p i).num.natAbs,(p i).den) := by
  rw [List.get_ofFn]
  simp [arc,number]

def explicit (hp : ∀ i, 0 ≤ p i) :
    Representation G ts p k a b (encode G ts p k a b u d) where
  v := u
  e := number G p u d
  ends i := congrArg Prod.fst (record G p u d i)
  terminals := rfl
  price i := by
    change ((↑((List.ofFn (arc G p u d)).get (number G p u d i)).2.1 : ℚ) /
      ↑((List.ofFn (arc G p u d)).get (number G p u d i)).2.2) = p i
    rw [record]
    dsimp only
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hp i))]
    exact Rat.num_div_den _
  numbers := ⟨rfl,rfl,rfl⟩

theorem legal (ha : 0 < a) (hab : a ≤ b) :
    Wire.wellFormed (encode G ts p k a b u d) := by
  refine ⟨ha,hab,?_⟩
  intro i
  change Fin (List.ofFn (arc G p u d)).length at i
  change 0 < ((List.ofFn (arc G p u d)).get i).2.2
  rw [List.get_ofFn]
  exact Rat.den_pos _

theorem general [Fintype V] [Fintype E] (hp : ∀ i, 0 ≤ p i)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ g, Wire.wellFormed g ∧ Nonempty (Representation G ts p k a b g) :=
  ⟨_,legal G ts p k a b (Fintype.equivFin V) (Fintype.equivFin E) ha hab,
    ⟨explicit _ _ _ _ _ _ _ _ hp⟩⟩

end Representation

end KSum

namespace KSum
namespace EndToEnd

open Readback (Verified terminals prices k epsilon value cost bought impossible)

variable (g : Wire.Instance)

/-- On the success branch every item of the dual and every physical ID
is read back from the emitted payload. Both minima are attained. -/
structure Answer (A : Wire.Answer) : Prop where
  data : Verified g A
  dual : KSum.dual (Wire.graph g) (terminals g) (k g) (prices g)
    Finset.univ (Readback.partition g A) (fun i => (Readback.weight A i : ℝ))
  exactValue : Wire.interpret A.2.1 = value g A
  checks : Readback.ListLimits g A
  chain : ∀ i j : Readback.Index A, i ≤ j →
    refines (terminals g) (Readback.partition g A i) (Readback.partition g A j)
  count : A.2.2.length ≤ (terminals g).card - k g
  optima :
    ∃ F, Physical.Optimal (Wire.graph g) (terminals g) (k g) (prices g) F ∧
      IsLeast (Partition.prices (Wire.graph g) (terminals g) (k g) (prices g))
        (Physical.bill (prices g) F) ∧
      IsLeast (values (Wire.graph g) (terminals g) (k g) (prices g))
        (lp (Wire.graph g) (terminals g) (k g) (prices g)) ∧
      (value g A : ℝ) ≤ lp (Wire.graph g) (terminals g) (k g) (prices g) ∧
      lp (Wire.graph g) (terminals g) (k g) (prices g) ≤ Physical.bill (prices g) F ∧
      Physical.bill (prices g) F ≤ (cost g A : ℝ) ∧
      (cost g A : ℝ) ≤ (Real.log 4 + epsilon g) * (value g A : ℝ) ∧
      Physical.bill (prices g) F ≤ Real.log 4 * lp (Wire.graph g) (terminals g) (k g) (prices g)
  extraction :
    let es := Readback.edges g A.1
    let P := Partition.groupList (Wire.graph g) (terminals g) es
    let trees := Partition.treeList (Wire.graph g) es
    Partition.Feasible (Wire.graph g) (terminals g) (k g) P ∧
      Partition.Realization (Wire.graph g) (terminals g) (bought g A) P trees ∧
      Partition.cost (Wire.graph g) (prices g) P ≤ ∑ K ∈ P, Physical.bill (prices g) (trees K) ∧
      (∑ K ∈ P, Physical.bill (prices g) (trees K)) ≤ (cost g A : ℝ)

theorem prices_nonneg (i) : 0 ≤ prices g i :=
  Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem answer {A : Wire.Answer} (ha : Verified g A) : Answer g A := by
  have hk : k g ≤ (terminals g).card := by
    obtain ⟨R,hR,he⟩ := ha.quota
    exact he ▸ Finset.card_le_card hR.subset
  have feas : ∃ F, Physical.Forest (Wire.graph g) F ∧
      Physical.Quota (Wire.graph g) F (terminals g) (k g) := ⟨_,ha.forest,ha.quota⟩
  obtain ⟨F,ho,hl,hu⟩ := K2 _ _ (prices_nonneg g) _ _ hk feas
  obtain ⟨hp,hr,he,hc⟩ := Partition.list_bound _ _ _ _ (prices_nonneg g)
    (Readback.edges g A.1) ha.forest ha.quota
  refine ⟨ha,ha.dual,ha.printed_value,ha.list_limits,fun _ _ h => ha.chain_rows h,?_,
    ⟨F,ho,Partition.optimum _ _ _ _ (prices_nonneg g) ho,
      lp_minimum _ _ _ _ (prices_nonneg g) feas,ha.lower,hl,(ha.optimal ho).2.2.1,ha.upper,hu⟩,
    hp,hr,he,hc.trans_eq (Readback.cost_cast g A).symm⟩
  simpa only [Readback.names_card] using ha.rowCount

def Outcome (t : Wire.Tape) : Prop :=
  (t = [false] ∧ impossible g) ∨
    ∃ payload A, t = true :: payload ∧ Wire.answerCodec.get payload = some (A,[]) ∧ Answer g A

theorem output (hw : Wire.wellFormed g) :
    Outcome g (Wire.machine (Wire.input.put g)) := by
  rcases Readback.K1_data g hw with hf | ⟨p,A,ht,hd,ha⟩
  · exact Or.inl hf
  · exact Or.inr ⟨p,A,ht,hd,answer g ha⟩

theorem reject_iff (hw : Wire.wellFormed g) :
    (Wire.machine (Wire.input.put g)) = [false] ↔
      ¬ ∃ P, Partition.Feasible (Wire.graph g) (terminals g) (k g) P := by
  rw [Readback.rejected_iff hw,Partition.feasible_iff]
  rfl

end EndToEnd

namespace Representation
variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {G : Network V E} {ts : List V} {p : E → ℚ} {k a b : ℕ}
    {g : Wire.Instance} (f : Representation G ts p k a b g)

def restore (A : Wire.Answer) : Finset E :=
  (Readback.bought g A).map f.e.symm.toEmbedding

omit [DecidableEq E] in
theorem labels : Readback.terminals g = ts.toFinset.map f.v.toEmbedding := by
  rw [Readback.terminals,f.terminals]
  ext x
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_map,Equiv.toEmbedding_apply]

theorem quota_fwd {S : Finset E} (hq : Physical.Quota G S ts.toFinset k) :
    Physical.Quota (Wire.graph g) (S.map f.e.toEmbedding)
      (Readback.terminals g) (Readback.k g) := by
  rw [f.labels,Readback.k,f.numbers.1]
  exact f.toRelabel.quota hq

theorem restore_output (A : Wire.Answer) (ha : Readback.Verified g A) :
    Physical.Forest G (f.restore A) ∧ Physical.Quota G (f.restore A) ts.toFinset k ∧
    Physical.bill (fun e => (p e : ℝ)) (f.restore A) = (Readback.cost g A : ℝ) ∧
    ∀ S, Physical.Forest G S → Physical.Quota G S ts.toFinset k →
      (Readback.value g A : ℝ) ≤ Physical.bill (fun e => (p e : ℝ)) S ∧
      Physical.bill (fun e => (p e : ℝ)) (f.restore A) ≤
        (Real.log 4 + (a:ℝ)/b) * Physical.bill (fun e => (p e : ℝ)) S := by
  have hq := f.toRelabel.inv.quota ha.quota
  rw [f.labels,Readback.k,f.numbers.1] at hq
  simp only [Relabel.inv,Relabel.unmap] at hq
  have hprice (i) : Readback.prices g (f.e i) = (p i:ℝ) := by
    rw [Readback.prices,f.price]
  have hinv (i) : (p (f.toRelabel.inv.e i):ℝ) = Readback.prices g i := by
    obtain ⟨e,rfl⟩ := f.e.surjective i
    rw [hprice]
    simp [Relabel.inv]
  have he := (f.toRelabel.inv.bill (q := fun e => (p e:ℝ)) hinv (Readback.bought g A)).trans (Readback.cost_cast g A).symm
  refine ⟨f.toRelabel.inv.forest ha.forest,hq,he,?_⟩
  intro S hs ht
  have h := ha.cost_sandwich _ (f.toRelabel.forest hs) (f.quota_fwd ht)
  rw [f.toRelabel.bill (p := fun e => (p e:ℝ)) (q := Readback.prices g) hprice,Readback.epsilon,f.numbers.2.1,f.numbers.2.2] at h
  exact ⟨h.1,he.le.trans h.2⟩

theorem restored (hw : Wire.wellFormed g) :
    let out := (Wire.machine (Wire.input.put g))
    (out = [false] ∧ ¬ ∃ S, Physical.Forest G S ∧ Physical.Quota G S ts.toFinset k) ∨
    ∃ A, Readback.read out = some A ∧ EndToEnd.Answer g A ∧
      Physical.Forest G (f.restore A) ∧ Physical.Quota G (f.restore A) ts.toFinset k ∧
      Physical.bill (fun e => (p e : ℝ)) (f.restore A) = (Readback.cost g A : ℝ) ∧
      ∀ S, Physical.Forest G S → Physical.Quota G S ts.toFinset k →
        (Readback.value g A : ℝ) ≤ Physical.bill (fun e => (p e : ℝ)) S ∧
        Physical.bill (fun e => (p e : ℝ)) (f.restore A) ≤
          (Real.log 4 + (a:ℝ)/b) * Physical.bill (fun e => (p e : ℝ)) S := by
  rcases EndToEnd.output g hw with ⟨ho,hi⟩|⟨t,A,ht,hd,hv⟩
  · refine Or.inl ⟨ho,?_⟩
    rintro ⟨S,hS,hq⟩
    exact hi ⟨_,f.toRelabel.forest hS,f.quota_fwd hq⟩
  · exact Or.inr ⟨A,by rw [ht,Readback.read,hd],hv,f.restore_output A hv.data⟩

end Representation

end KSum

/- External vertex and edge names. Pull back the decoded dual as well
as the purchased edge set. In particular D lower-bounds the LP on the
original graph, even if the chosen numbering is adversarial. -/
namespace KSum.Representation

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {G : Network V E} {ts : List V} {p : E → ℚ} {k a b : ℕ}
    {g : Wire.Instance} (f : Representation G ts p k a b g)

def pull (A : Wire.Answer) (i : Readback.Index A) (v : V) : V :=
  f.v.symm (Readback.partition g A i (f.v v))

omit [DecidableEq E] in
theorem parts_pull (A : Wire.Answer) (i : Readback.Index A) (K : Finset V) :
    parts K (f.pull A i) = parts (K.map f.v.toEmbedding) (Readback.partition g A i) := by
  have he : K.image (f.pull A i) =
      ((K.map f.v.toEmbedding).image (Readback.partition g A i)).map f.v.symm.toEmbedding := by
    ext x
    simp only [Finset.mem_image,Finset.mem_map,Equiv.toEmbedding_apply,pull]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
      exact ⟨v,hv,rfl⟩
  rw [parts,he,Finset.card_map]
  rfl

omit [DecidableEq E] in
theorem demand_pull (A : Wire.Answer) (i : Readback.Index A) :
    demand ts.toFinset k (f.pull A i) =
      demand (Readback.terminals g) (Readback.k g) (Readback.partition g A i) := by
  rw [demand,demand,f.parts_pull,f.labels,Readback.k,f.numbers.1]

omit [DecidableEq E] in
theorem dual_value (A : Wire.Answer) (ha : Readback.Verified g A) :
    dualValue ts.toFinset k Finset.univ (f.pull A) (fun i => (Readback.weight A i : ℝ)) =
      (Readback.value g A : ℝ) := by
  rw [Readback.value_dual ha.rows]
  simp only [dualValue,f.demand_pull]

omit [DecidableEq E] in
theorem chain (A : Wire.Answer) (ha : Readback.Verified g A) :
    A.2.2.length ≤ ts.toFinset.card - k ∧
    ∀ i j : Readback.Index A, i ≤ j →
      refines ts.toFinset (f.pull A i) (f.pull A j) := by
  have hlen := ha.rowCount
  rw [Readback.names_card,f.labels,Finset.card_map,Readback.k,f.numbers.1] at hlen
  refine ⟨hlen,?_⟩
  have hm (v) (hv : v ∈ ts.toFinset) : f.v v ∈ Readback.terminals g := by
    rw [f.labels]; exact Finset.mem_map.mpr ⟨v,hv,rfl⟩
  intro i j h u hu v hv eq
  exact congrArg f.v.symm (ha.chain_rows h _ (hm _ hu) _ (hm _ hv) (f.v.symm.injective eq))

variable [Fintype E]

theorem dual_pull (A : Wire.Answer) (ha : Readback.Verified g A) :
    dual G ts.toFinset k (fun e => (p e : ℝ)) Finset.univ (f.pull A)
      (fun i => (Readback.weight A i : ℝ)) := by
  refine ⟨ha.dual.1,?_⟩
  intro K hk
  obtain ⟨hsub,hsize,_⟩ := (mem_columns G _).mp hk
  obtain ⟨F,hF,hp,_⟩ := columnCost_spec G _ (fun e => (p e:ℝ)) hk
  have hspan : spans (Wire.graph g) (F.map f.e.toEmbedding) (K.map f.v.toEmbedding) := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    exact f.toRelabel.walk (hF u hu v hv)
  have hmem : K.map f.v.toEmbedding ∈ columns (Wire.graph g) (Readback.terminals g) := by
    rw [mem_columns,f.labels,Finset.card_map]
    exact ⟨Finset.map_subset_map.mpr hsub,hsize,_,hspan⟩
  have he (i) : Readback.prices g (f.e i) = (p i:ℝ) := by rw [Readback.prices,f.price]
  have hb := ((columnCost_spec _ _ (Readback.prices g) hmem).choose_spec.2.2 _ hspan).trans_eq
    ((f.toRelabel.bill (p := fun e => (p e:ℝ)) (q := Readback.prices g) he F).trans hp)
  refine le_trans ?_ ((ha.dual.2 _ hmem).trans hb)
  simp only [contribution,f.demand_pull,f.parts_pull,le_refl]

/-- All fields interpreted with the original vertex and edge names. -/
structure Solution (A : Wire.Answer) : Prop where
  data : EndToEnd.Answer g A
  forest : Physical.Forest G (f.restore A)
  quota : Physical.Quota G (f.restore A) ts.toFinset k
  cost : Physical.bill (fun e => (p e : ℝ)) (f.restore A) = (Readback.cost g A : ℝ)
  feasible : dual G ts.toFinset k (fun e => (p e : ℝ)) Finset.univ (f.pull A)
    (fun i => (Readback.weight A i : ℝ))
  value : dualValue ts.toFinset k Finset.univ (f.pull A) (fun i => (Readback.weight A i : ℝ)) =
    (Readback.value g A : ℝ)
  count : A.2.2.length ≤ ts.toFinset.card - k
  nested : ∀ i j : Readback.Index A, i ≤ j → refines ts.toFinset (f.pull A i) (f.pull A j)
  guarantee :
    let c (i : E) := (p i:ℝ)
    ∃ F, Physical.Optimal G ts.toFinset k c F ∧
      IsLeast (Partition.prices G ts.toFinset k c) (Physical.bill c F) ∧
      IsLeast (values G ts.toFinset k c) (lp G ts.toFinset k c) ∧
      (Readback.value g A:ℝ) ≤ lp G ts.toFinset k c ∧
      lp G ts.toFinset k c ≤ Physical.bill c F ∧
      Physical.bill c F ≤ Physical.bill c (f.restore A) ∧
      Physical.bill c (f.restore A) ≤ (Real.log 4 + (a:ℝ)/b) * (Readback.value g A:ℝ) ∧
      Physical.bill c F ≤ Real.log 4 * lp G ts.toFinset k c

def Solved (t : Wire.Tape) : Prop :=
    (t = [false] ∧ ¬ ∃ S, Physical.Forest G S ∧ Physical.Quota G S ts.toFinset k) ∨
    ∃ A, Readback.read t = some A ∧ f.Solution A

theorem solved [Fintype V] (hw : Wire.wellFormed g) :
    f.Solved (Wire.machine (Wire.input.put g)) := by
  rcases f.restored hw with no | ⟨A,hr,hA,hf,hq,hc,_⟩
  · exact Or.inl no
  let c := fun i => (p i:ℝ)
  have hn (i) : 0 ≤ c i := by
    unfold c
    rw [← f.price i]
    exact EndToEnd.prices_nonneg g (f.e i)
  have feas : ∃ F, Physical.Forest G F ∧ Physical.Quota G F ts.toFinset k := ⟨_,hf,hq⟩
  have hk : k ≤ ts.toFinset.card := by
    obtain ⟨R,hR,h⟩ := hq
    exact h ▸ Finset.card_le_card hR.subset
  have hd := f.dual_pull A hA.data
  have he := f.dual_value A hA.data
  obtain ⟨n,t⟩ := f.chain A hA.data
  obtain ⟨F,ho,hl,hu⟩ := K2 G c hn ts.toFinset k hk feas
  have hv := dual_le_lp G ts.toFinset k c _ _ _ hn feas hd
  rw [he] at hv
  have hb := hA.data.upper
  rw [Readback.epsilon,f.numbers.2.1,f.numbers.2.2] at hb
  exact Or.inr ⟨A,hr,hA,hf,hq,hc,hd,he,n,t,F,ho,Partition.optimum _ _ _ _ hn ho,
    lp_minimum _ _ _ _ hn feas,hv,hl,ho.2.2 _ hf hq,hc.le.trans hb,hu⟩

end KSum.Representation

/- The decoded physical answer contains no detached, terminal-free
   component, even a zero-price one. Tree costs sum to exactly its bill. -/
namespace KSum.EndToEnd
open Readback (terminals k prices bought cost)
open Partition (treeList groupList)

section
variable {V E : Type} [DecidableEq V] [DecidableEq E] (G : Network V E)
    (T : Finset V) (os : List E)

/-- Include the isolated terminal itself in its tree's vertex set. -/
def belongs (K : Finset V) (x : V) : Prop :=
  ∃ u ∈ K, Physical.Reach G (treeList G os K) u x

private theorem label_of {K : Finset V} (hk : K ∈ groupList G T os) {x : V}
    (hx : belongs G os K x) :
    K = Partition.block T (Partition.labels G os) x := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨u,hu,hw⟩ := hx
  have hr : Physical.Reach G os.toFinset u x :=
    Physical.reach_mono G (Finset.filter_subset _ _) hw
  have he : Partition.labels G os i = Partition.labels G os x :=
    (Finset.mem_filter.mp hu).2.trans ((Partition.labels_iff G os u x).mpr hr)
  simp only [Partition.block,he]

theorem no_meeting {K J : Finset V} (hk : K ∈ groupList G T os)
    (hj : J ∈ groupList G T os) {x : V} (hx : belongs G os K x)
    (hy : belongs G os J x) : K = J :=
  (label_of G T os hk hx).trans (label_of G T os hj hy).symm

end

variable (g : Wire.Instance) (A : Wire.Answer)

abbrev ids := Readback.edges g A.1
abbrev P := groupList (Wire.graph g) (terminals g) (ids g A)
abbrev tree := treeList (Wire.graph g) (ids g A)

/-- An exact decomposition of the purchased edge list, not a reoptimization. -/
structure Exact : Prop where
  answer : Answer g A
  all : (P g A).biUnion (tree g A) = bought g A
  separate : ∀ K ∈ P g A, ∀ J ∈ P g A, ∀ x,
    belongs (Wire.graph g) (ids g A) K x →
      belongs (Wire.graph g) (ids g A) J x → K = J
  invoice : (∑ K ∈ P g A, Physical.bill (prices g) (tree g A K)) = (cost g A : ℝ)

theorem exact_cover (ha : Answer g A) : Exact g A := by
  obtain ⟨hp,hr,_⟩ := ha.extraction
  obtain ⟨q,hq,hu⟩ := Partition.union_quota (Wire.graph g) (terminals g) (k g)
    hp (tree g A) (fun K hK => (hr.trees K hK).1.connected)
  have hs : (P g A).biUnion (tree g A) = bought g A := ha.data.minimal _ hr.subset q hq hu
  refine ⟨ha,hs,fun _ hk _ hj _ hx hy => no_meeting _ _ _ hk hj hx hy,?_⟩
  rw [Readback.cost_cast]
  unfold Physical.bill
  rw [← Finset.sum_biUnion hr.disjoint,hs]

/-- The independent minimum for the returned grouping, the delivered
    trees, and the lower bound computed from the printed rows. -/
theorem Exact.comparison {g : Wire.Instance} {A : Wire.Answer} (ha : Exact g A)
    {Q : Finset (Finset (Readback.Vertex g))}
    (hQ : Partition.Feasible (Wire.graph g) (terminals g) (k g) Q) :
    let S := ∑ K ∈ P g A, Physical.bill (prices g) (tree g A K)
    let r := Real.log 4 + Readback.epsilon g
    Partition.cost (Wire.graph g) (prices g) (P g A) ≤ S ∧
      S = (cost g A : ℝ) ∧
      S ≤ r * (Readback.value g A : ℝ) ∧
      r * (Readback.value g A : ℝ) ≤ r * Partition.cost (Wire.graph g) (prices g) Q := by
  have hn : 0 ≤ Readback.epsilon g := by unfold Readback.epsilon; positivity
  have hb := Partition.lp_le_cost _ _ _ _ (prices_nonneg g) hQ
  exact ⟨ha.answer.extraction.2.2.1,ha.invoice,ha.invoice.le.trans ha.answer.data.upper,
    mul_le_mul_of_nonneg_left (ha.answer.data.lower.trans hb) (add_nonneg log_four_bounds.1 hn)⟩

end KSum.EndToEnd

/-! ## Omitting terminal-free components

Quota counts components on the terminals. We now impose explicitly that
every selected edge belongs to such a component and relate the two minima.
-/
namespace KSum

section Feasibility
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Network V E) (T : Finset V) (k : ℕ)

/-- Every retained component contains a terminal. The second endpoint
    of an edge is adjacent to the first. -/
def solution (F : Finset E) : Prop :=
  Physical.Forest G F ∧ Physical.Quota G F T k ∧
    ∀ e ∈ F, ∃ t ∈ T, Physical.Reach G F t (G.ends e).1

theorem minimal_solution {F : Finset E}
    (hf : Physical.Forest G F) (hq : Physical.Quota G F T k)
    (hs : ∀ X ⊆ F, ∀ b ≤ k, Physical.Quota G X T b → X = F) :
    solution G T k F := by
  have h (u v : V) : Partition.labels G F.toList u = Partition.labels G F.toList v ↔
      Physical.Reach G F u v := by rw [Partition.labels_iff,Finset.toList_toFinset]
  obtain ⟨hp,hr⟩ := Partition.extract G T k F _ h hf hq
  obtain ⟨b,hb,hu⟩ := Partition.union_quota G T k hp _
    (fun K hK => (hr.trees K hK).1.connected)
  have hall := hs _ hr.subset b hb hu
  refine ⟨hf,hq,?_⟩
  intro e he
  obtain ⟨K,hK,hmem⟩ := Finset.mem_biUnion.mp (hall.symm ▸ he)
  obtain ⟨t,ht,hw⟩ := (hr.trees K hK).1.attached e hmem
  have hk : t ∈ T := by rw [← hp.cover]; exact Finset.mem_biUnion.mpr ⟨K,hK,ht⟩
  exact ⟨t,hk,Physical.reach_mono G
    (fun i hi => hr.subset (Finset.mem_biUnion.mpr ⟨K,hK,hi⟩)) hw⟩

/-- Dropping unused components cannot increase the optimum, including
    when some of them cost zero. -/
theorem prune {F : Finset E} (hq : Physical.Quota G F T k) :
    ∃ X ⊆ F, solution G T k X := by
  have hk : k ≤ T.card := by
    obtain ⟨R,hR,hr⟩ := hq
    exact hr ▸ Finset.card_le_card hR.subset
  have hq' : Physical.Quota G F.toList.toFinset T k := by simpa only [Finset.toList_toFinset] using hq
  obtain ⟨os,_,o⟩ := Decode.recover_complete G T k F.toList hk ⟨k,le_rfl,hq'⟩
  exact ⟨os.toFinset,o.subset.trans (Finset.toList_toFinset F).le,
    minimal_solution G T k o.forest o.quota o.minimal⟩

theorem solution_value (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) {F : Finset E}
    (ho : Physical.Optimal G T k c F) :
    IsLeast {v | ∃ A, solution G T k A ∧ Physical.bill c A = v} (Physical.bill c F) := by
  obtain ⟨A,hA,hs⟩ := prune G T k ho.2.1
  have hle : Physical.bill c A ≤ Physical.bill c F :=
    Finset.sum_le_sum_of_subset_of_nonneg hA (fun e _ _ => hc e)
  refine ⟨⟨A,hs,le_antisymm hle (ho.2.2 _ hs.1 hs.2.1)⟩,?_⟩
  rintro _ ⟨B,hB,rfl⟩
  exact ho.2.2 B hB.1 hB.2.1

end Feasibility
end KSum
