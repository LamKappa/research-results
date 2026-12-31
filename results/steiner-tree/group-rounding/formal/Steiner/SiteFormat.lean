import Steiner.SiteSolver

/-!
# Public bit-string input and output for the facility problem

The prefix of the instance is exactly the numbered-graph format in
KSum.Wire. Here its terminal list is the customer list. A candidate
site list and a table of nonnegative rational fees follow it, in that
order. The table has one entry per vertex, but only listed sites may
open. Edge IDs are positions in the original arc list. Parallel IDs,
loops, repeated customer or site names and empty inputs are allowed.

A malformed or noncanonical tape returns the empty word. A valid but
infeasible instance returns one zero bit. A success starts with one
followed by the two lists of IDs, with no other payload.
-/

namespace KSum.Facility.Tape

abbrev Fee := ℕ × ℕ
abbrev Data (n : ℕ) := Wire.Data n × List (Fin n) × List Fee
abbrev Instance := (n : ℕ) × Data n

def dataCodec (n : ℕ) : Wire.Codec (Data n) :=
  (Wire.dataCodec n).pair ((Wire.idCodec n).list.pair
    (Wire.natCodec.pair Wire.natCodec).list)

def input : Wire.Codec Instance where
  put g := Wire.unary g.1 ++ (dataCodec g.1).put g.2
  get t := (Wire.getUnary t).bind fun u =>
    ((dataCodec u.1).get u.2).map fun r => (⟨u.1, r.1⟩,r.2)
  roundtrip g t := by
    obtain ⟨n, z⟩ := g
    simp only [List.append_assoc, Wire.getUnary_put, Option.bind_some,
      Wire.Codec.roundtrip, Option.map_some]

variable (g : Instance)

abbrev base : Wire.Instance := ⟨g.1, g.2.1⟩
abbrev Vertex := Fin g.1
abbrev arcs : List (Wire.Arc g.1) := g.2.1.1
abbrev Edge := Fin (arcs g).length
def network : Network (Vertex g) (Edge g) := Wire.graph (base g)
def price : Edge g → ℚ := Wire.price (base g)
def customers : List (Vertex g) := Wire.terminals (base g)
def budget := Wire.quota (base g)
def epsNum := Wire.epsNum (base g)
def epsDen := Wire.epsDen (base g)
def sites : List (Vertex g) := g.2.2.1
def table : List Fee := g.2.2.2
def record (v : Vertex g) : Fee := (table g)[v.val]?.getD (0,1)
def fee (v : Vertex g) : ℚ := ((record g v).1 : ℚ) / (record g v).2

def vertices : List (Vertex g) := List.finRange g.1
def edges : List (Edge g) := List.finRange (arcs g).length

/-- All rational fields carry an explicit positive denominator. -/
def wellFormed : Prop :=
  Wire.wellFormed (base g) ∧ (table g).length = g.1 ∧ ∀ r ∈ table g, 0 < r.2

def check : Bool :=
  decide (0 < epsNum g ∧ epsNum g ≤ epsDen g) &&
    (arcs g).all (fun e => decide (0 < e.2.2)) &&
    decide ((table g).length = g.1) && (table g).all (fun r => decide (0 < r.2))

theorem check_iff : check g = true ↔ wellFormed g := by
  have hden : (∀ e ∈ arcs g, 0 < e.2.2) ↔ ∀ i, 0 < Wire.den (base g) i := by
    constructor
    · intro h i
      exact h _ (List.get_mem (arcs g) i)
    · intro h e he
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      exact h i
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hden,
    wellFormed, Wire.wellFormed, and_assoc]
  rfl

theorem record_mem (hw : wellFormed g) (v : Vertex g) : record g v ∈ table g := by
  have hv : v.val < (table g).length := hw.2.1.symm ▸ v.isLt
  rw [record, List.getElem?_eq_getElem hv]
  exact List.getElem_mem hv

theorem fee_den_pos (hw : wellFormed g) (v : Vertex g) : 0 < (record g v).2 :=
  hw.2.2 _ (record_mem g hw v)

theorem price_nonneg (i : Edge g) : 0 ≤ price g i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fee_nonneg (i : Vertex g) : 0 ≤ fee g i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem edge_complete (i : Edge g) : i ∈ edges g := List.mem_finRange i
theorem vertex_complete (i : Vertex g) : i ∈ vertices g := List.mem_finRange i

def parse (t : Wire.Tape) : Option Instance :=
  match input.get t with
  | some (x, []) => if check x && decide (t = input.put x) then some x else none
  | _ => none

theorem input_roundtrip : input.get (input.put g) = some (g, []) := by
  simpa using input.roundtrip g []

theorem parse_iff (t : Wire.Tape) : parse t = some g ↔ t = input.put g ∧ wellFormed g := by
  constructor
  · unfold parse
    split
    · split
      · rename_i ht
        intro eq
        obtain rfl := Option.some.inj eq
        exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2,
          (check_iff _).mp (Bool.and_eq_true_iff.mp ht).1⟩
      · simp
    · simp
  · rintro ⟨rfl, hw⟩
    simp [parse, input_roundtrip, (check_iff _).mpr hw]

abbrev Answer := List ℕ × List ℕ
def answerCodec : Wire.Codec Answer := Wire.natCodec.list.pair Wire.natCodec.list

def serialize (z : List (Edge g) × List (Vertex g)) : Answer :=
  (z.1.map Fin.val, z.2.map Fin.val)

/-- This call is the same executable whose trials optimize the decoded
rational cost. Only the parsed fields and the two ranges of IDs enter it. -/
def evaluate : Option (List (Edge g) × List (Vertex g)) :=
  Facility.solve (network g) (edges g) (price g) (fee g) (vertices g)
    (customers g) (sites g) (budget g) (epsNum g) (epsDen g)

def run : Wire.Tape :=
  match evaluate g with
  | none => [false]
  | some z => true :: answerCodec.put (serialize g z)

def machine (t : Wire.Tape) : Wire.Tape :=
  match parse t with
  | none => []
  | some x => run x

theorem machine_put (hw : wellFormed g) : machine (input.put g) = run g := by
  rw [machine, (parse_iff g _).mpr ⟨rfl, hw⟩]

theorem malformed_iff (t : Wire.Tape) :
    machine t = [] ↔ ¬ ∃ x, t = input.put x ∧ wellFormed x := by
  constructor
  · rintro h ⟨x, rfl, hw⟩
    rw [machine_put x hw, run] at h
    split at h <;> contradiction
  · intro h
    rw [machine]
    cases he : parse t with
    | none => rfl
    | some x => exact (h ⟨x, (parse_iff x t).mp he⟩).elim

def read : Wire.Tape → Option Answer
  | true :: t =>
    match answerCodec.get t with
    | some (z, []) => some z
    | _ => none
  | _ => none

theorem read_put (a : Answer) : read (true :: answerCodec.put a) = some a := by
  have eq : answerCodec.get (answerCodec.put a) = some (a, []) := by
    simpa using answerCodec.roundtrip a []
  rw [read, eq]

def indices (n : ℕ) (ids : List ℕ) : List (Fin n) :=
  ids.filterMap (fun i => if h : i < n then some ⟨i, h⟩ else none)

theorem indices_map {n : ℕ} (xs : List (Fin n)) : indices n (xs.map Fin.val) = xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [indices, i.isLt] at ih ⊢

def edgeIDs (A : Answer) : List (Edge g) := indices (arcs g).length A.1
def siteIDs (A : Answer) : List (Vertex g) := indices g.1 A.2
def bought (A : Answer) := (edgeIDs g A).toFinset
def opened (A : Answer) := (siteIDs g A).toFinset
def cost (A : Answer) := physicalCost (price g) (fee g) (bought g A) (opened g A)

end KSum.Facility.Tape

/-!
# Exact input size

All variable-size counts other than the budget and the precision are
explicit unary headers. The remaining fields are self-delimiting binary
integers. Fractions need not be reduced. In particular a huge budget
uses its binary length rather than a unary number of trials.
-/

namespace KSum.Facility.Tape
open Bits

private theorem unary_len (n : ℕ) : (Wire.unary n).length = n + 1 := by
  simp [Wire.unary]

private theorem pair_len {A B : Type} (p : Wire.Codec A) (q : Wire.Codec B)
    (x : A × B) : ((p.pair q).put x).length = (p.put x.1).length + (q.put x.2).length :=
  List.length_append

/-- A repeated field containing a fixed number of binary integers. -/
theorem list_len {A : Type} (a : Wire.Codec A) (b : A → ℕ) (d : ℕ)
    (ha : ∀ x, (a.put x).length = 2 * b x + d) (xs : List A) :
    (a.list.put xs).length = xs.length + 1 + (2 * (xs.map b).sum + d * xs.length) := by
  have flat : (xs.flatMap a.put).length = 2 * (xs.map b).sum + d * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, ha, ih, List.map_cons, List.sum_cons,
        List.length_cons, Nat.mul_add d]
      omega
  change (Wire.unary xs.length ++ xs.flatMap a.put).length = _
  rw [List.length_append, unary_len, flat]

def feeBits (r : Fee) := bitLength r.1 + bitLength r.2
def idBits {n : ℕ} (v : Fin n) := bitLength v.val
def arcBits {n : ℕ} (e : Wire.Arc n) := idBits e.1.1 + idBits e.1.2 + feeBits e.2

def feeCodec : Wire.Codec Fee := Wire.natCodec.pair Wire.natCodec
def arcCodec (n : ℕ) : Wire.Codec (Wire.Arc n) :=
  ((Wire.idCodec n).pair (Wire.idCodec n)).pair feeCodec

private theorem fee_len (r : Fee) : (feeCodec.put r).length = 2 * feeBits r + 2 := by
  rw [feeCodec, pair_len, Wire.nat_length, Wire.nat_length, feeBits]
  omega

private theorem id_len {n : ℕ} (v : Fin n) : ((Wire.idCodec n).put v).length = 2 * idBits v + 1 :=
  Wire.nat_length _

private theorem arc_len {n : ℕ} (e : Wire.Arc n) :
    ((arcCodec n).put e).length = 2 * arcBits e + 4 := by
  rw [arcCodec, pair_len, pair_len, id_len, id_len, fee_len, arcBits]
  omega

variable (g : Instance)

def length := (input.put g).length

/-- Count payload bits for *all* binary fields, including repeated IDs. -/
def payload :=
  ((arcs g).map arcBits).sum + ((customers g).map idBits).sum +
    ((sites g).map idBits).sum + ((table g).map feeBits).sum +
    bitLength (budget g) + bitLength (epsNum g) + bitLength (epsDen g)

def numerals :=
  4 * (arcs g).length + (customers g).length + (sites g).length + 2 * (table g).length + 3

def headers :=
  g.1 + (arcs g).length + (customers g).length + (sites g).length + (table g).length + 5

theorem length_exact : length g = headers g + 2 * payload g + numerals g := by
  change (Wire.unary g.1 ++
    (((arcCodec g.1).list.put (arcs g) ++
      ((Wire.idCodec g.1).list.put (customers g) ++
        (Wire.natCodec.put (budget g) ++
          (Wire.natCodec.put (epsNum g) ++ Wire.natCodec.put (epsDen g))))) ++
      ((Wire.idCodec g.1).list.put (sites g) ++ feeCodec.list.put (table g)))).length = _
  simp only [List.length_append, unary_len, list_len (arcCodec g.1) arcBits 4 arc_len,
    list_len (Wire.idCodec g.1) idBits 1 id_len, list_len feeCodec feeBits 2 fee_len,
    Wire.nat_length, headers, payload, numerals]
  omega

/-- The program does not need a separate bound on record counts or on
the bit sizes of prices, precision, or the hard budget. -/
structure Bounds (L : ℕ) : Prop where
  vertices : g.1 ≤ L
  records : (arcs g).length ≤ L
  clients : (customers g).length ≤ L
  candidates : (sites g).length ≤ L
  fees : (table g).length ≤ L
  allBinary : 2 * payload g ≤ L
  arc : ∀ e ∈ arcs g, arcBits e ≤ L
  price : ∀ i : Edge g,
    bitLength (Wire.num (base g) i) + bitLength (Wire.den (base g) i) ≤ L
  fee : ∀ v : Vertex g, feeBits (record g v) ≤ L
  hardBudget : bitLength (budget g) ≤ L
  precision : bitLength (epsNum g) + bitLength (epsDen g) ≤ L

theorem bounds (hw : wellFormed g) : Bounds g (length g) := by
  have total := length_exact g
  have hc : headers g ≤ length g := by omega
  unfold headers at hc
  have hp : 2 * payload g ≤ length g := by omega
  have hd := hp
  unfold payload at hd
  have edges (e : Wire.Arc g.1) (he : e ∈ arcs g) : arcBits e ≤ length g := by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := arcBits) he)
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, hp, edges,
    ?_, ?_, by omega, by omega⟩
  · intro i
    have := edges _ (List.get_mem (arcs g) i)
    change feeBits ((arcs g).get i).2 ≤ _
    unfold arcBits at this
    omega
  · intro v
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := feeBits) (record_mem g hw v))
    omega

/-- Every original numerator and denominator fits in the tape length. -/
theorem numbers_fit (hw : wellFormed g) :
    (∀ i : Edge g, Wire.num (base g) i < 2 ^ length g ∧
      Wire.den (base g) i < 2 ^ length g) ∧
    (∀ v : Vertex g, (record g v).1 < 2 ^ length g ∧ (record g v).2 < 2 ^ length g) ∧
    budget g < 2 ^ length g ∧ epsNum g < 2 ^ length g ∧ epsDen g < 2 ^ length g := by
  have H := bounds g hw
  have small (x : ℕ) (h : bitLength x ≤ length g) : x < 2 ^ length g :=
    lt_of_lt_of_le (lt_pow_bitLength x) (Nat.pow_le_pow_right (by decide) h)
  have p := H.precision
  refine ⟨?_, ?_, small _ H.hardBudget, small _ (by omega), small _ (by omega)⟩
  · intro i
    have hi := H.price i
    exact ⟨small _ (by omega), small _ (by omega)⟩
  · intro v
    have hv := H.fee v
    unfold feeBits at hv
    exact ⟨small _ (by omega), small _ (by omega)⟩

private theorem bit_mono {i j : ℕ} (h : i ≤ j) : bitLength i ≤ bitLength j := by
  by_cases hz : i = 0
  · rw [hz]
    exact Nat.succ_le_succ (Nat.zero_le _)
  · exact (Nat.log2_lt hz).mpr (lt_of_le_of_lt h (lt_pow_bitLength _))

def rationalBits (q : ℚ) := bitLength q.num.natAbs + bitLength q.den

theorem rationalBits_le (n d : ℕ) (hd : 0 < d) :
    rationalBits ((n : ℚ) / d) ≤ bitLength n + bitLength d := by
  rw [rationalBits, Rat.natCast_div_eq_divInt, Rat.divInt_ofNat, Rat.num_mkRat, Rat.den_mkRat,
    ite_eq_right hd.ne', ite_eq_right hd.ne', ← Int.natCast_ediv, Int.natAbs_natCast]
  exact Nat.add_le_add (bit_mono (Nat.div_le_self _ _)) (bit_mono (Nat.div_le_self _ _))

/-- The rationals consumed by the search have reduced numerators and
denominators whose combined bit width fits the same length bound. -/
theorem reduced_widths (hw : wellFormed g) :
    (∀ i, rationalBits (price g i) ≤ length g) ∧
    (∀ v, rationalBits (fee g v) ≤ length g) ∧
    rationalBits ((epsNum g : ℚ) / epsDen g) ≤ length g := by
  have b := bounds g hw
  exact ⟨fun i => (rationalBits_le _ _ (hw.1.2.2 i)).trans (b.price i),
    fun v => (rationalBits_le _ _ (fee_den_pos g hw v)).trans (b.fee v),
    (rationalBits_le _ _ (hw.1.1.trans_le hw.1.2.1)).trans b.precision⟩

private theorem list_output {n L : ℕ} (hl : n ≤ L) (xs : List (Fin n)) (hn : xs.Nodup) :
    (Wire.natCodec.list.put (xs.map Fin.val)).length ≤ L + 1 + (2 * (L * L) + 1 * L) := by
  have count : (xs.map Fin.val).length ≤ L := by
    rw [List.length_map]
    exact hn.length_le_card.trans ((Fintype.card_fin n).le.trans hl)
  have sum : ((xs.map Fin.val).map bitLength).sum ≤ L * L := by
    refine le_trans (List.sum_le_length_nsmul _ L ?_) ?_
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
      exact (Nat.succ_le_succ (Nat.log2_le_self _)).trans (v.isLt.trans_le hl)
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ count
  rw [list_len Wire.natCodec bitLength 1 Wire.nat_length]
  omega

/-- Output size is a bound on the emitted word, not an elapsed-time
estimate for the computation. -/
theorem output_length (hw : wellFormed g) :
    (machine (input.put g)).length ≤ 4 * (length g * length g) + 4 * length g + 5 := by
  rw [machine_put g hw, run]
  cases hz : evaluate g with
  | none => simp only [List.length_cons, List.length_nil]; omega
  | some z =>
    obtain ⟨hn, hm, _⟩ := solve_some (price_nonneg g) (edge_complete g) hz
    have b := bounds g hw
    have l := list_output b.records z.1 hn
    have r := list_output b.vertices z.2 hm
    change (true :: answerCodec.put (serialize g z)).length ≤ _
    rw [List.length_cons, answerCodec, pair_len, serialize]
    dsimp only
    omega

end KSum.Facility.Tape

/-!
# Reading the result of the public program

The verification predicate mentions only the original numbered graph,
its inputs, and the two ID lists read from the tape. In particular the
site budget is on actual opened sites. The bound compares the total
decoded cost to the two portions of the same optimum.
-/

namespace KSum.Facility.Tape

variable (g : Instance)

def clients := (customers g).toFinset
def candidates := (sites g).toFinset
noncomputable def epsilon : ℝ := (epsNum g : ℝ) / epsDen g

def impossible : Prop :=
  ¬ ∃ F O, Served (network g) (clients g) (candidates g) (budget g) F O

structure Verified (A : Answer) : Prop where
  edgeIDs : (Tape.edgeIDs g A).map Fin.val = A.1
  siteIDs : (Tape.siteIDs g A).map Fin.val = A.2
  edgeRange : ∀ i ∈ A.1, i < (arcs g).length
  siteRange : ∀ i ∈ A.2, i < g.1
  listed : ∀ i ∈ A.2, i ∈ (sites g).map Fin.val
  edgesDistinct : A.1.Nodup
  sitesDistinct : A.2.Nodup
  served : Served (network g) (clients g) (candidates g) (budget g) (bought g A) (opened g A)
  attained : ∃ B U, PhysicalOpt (network g) (clients g) (candidates g) (price g) (fee g)
    (budget g) B U
  upper : ∀ B U, PhysicalOpt (network g) (clients g) (candidates g) (price g) (fee g)
      (budget g) B U →
    (cost g A : ℝ) ≤ (Real.log 4 + epsilon g) * (∑ e ∈ B, (price g e : ℝ)) +
      ∑ f ∈ U, (fee g f : ℝ)

theorem verified (hw : wellFormed g) {z : List (Edge g) × List (Vertex g)}
    (hz : evaluate g = some z) : Verified g (serialize g z) := by
  obtain ⟨hn, hm, sv⟩ := solve_some (price_nonneg g) (edge_complete g) hz
  have e : edgeIDs g (serialize g z) = z.1 := indices_map z.1
  have o : siteIDs g (serialize g z) = z.2 := indices_map z.2
  refine ⟨congrArg (List.map Fin.val) e, congrArg (List.map Fin.val) o, ?_, ?_, ?_,
    hn.map Fin.val_injective, hm.map Fin.val_injective, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
    exact v.isLt
  · intro i hi
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
    exact v.isLt
  · intro i hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    exact List.mem_map_of_mem (List.mem_toFinset.mp (sv.1 (List.mem_toFinset.mpr hv)))
  · rw [bought, opened, e, o]
    exact sv
  · exact optimum_exists _ _ (edge_complete g) ⟨_, _, sv⟩
  · intro B U best
    rw [cost, bought, opened, e, o]
    exact solve_upper (price_nonneg g) (fun i _ => fee_nonneg g i) (edge_complete g)
      (vertex_complete g) hw.1.1 hw.1.2.1 hz best

/-- Exact output, including the absence of trailing bits. -/
theorem output (hw : wellFormed g) :
    (machine (input.put g) = [false] ∧ impossible g) ∨
    ∃ A, machine (input.put g) = true :: answerCodec.put A ∧ Verified g A := by
  rw [machine_put g hw, run]
  cases hz : evaluate g with
  | none => exact Or.inl ⟨rfl, (solve_none_iff (price_nonneg g)
      (fun i _ => fee_nonneg g i) (edge_complete g)).mp hz⟩
  | some z => exact Or.inr ⟨_, rfl, verified g hw hz⟩

theorem reject_iff (hw : wellFormed g) :
    machine (input.put g) = [false] ↔ impossible g := by
  rcases output g hw with ⟨h, none⟩ | ⟨A, ok, v⟩
  · exact ⟨fun _ => none, fun _ => h⟩
  · rw [ok]
    exact ⟨by simp, fun h => (h ⟨_, _, v.served⟩).elim⟩

/-- Even if a caller uses the lower-level prefix decoder, every
successful answer consumes the full remaining output. -/
theorem decoded (hw : wellFormed g) {p r : Wire.Tape} {A : Answer}
    (hm : machine (input.put g) = true :: p)
    (hd : answerCodec.get p = some (A,r)) : r = [] ∧ Verified g A := by
  rcases output g hw with ⟨h, _⟩ | ⟨B, ok, hb⟩
  · rw [h] at hm
    cases hm
  rw [ok] at hm
  have h := (List.cons.inj hm).2
  rw [← h] at hd
  have hr : answerCodec.get (answerCodec.put B) = some (B,[]) := by
    simpa using answerCodec.roundtrip B []
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hr))
  exact ⟨rfl, hb⟩

theorem F1_readback (hw : wellFormed g) :
    match read (machine (input.put g)) with
    | none => impossible g
    | some A => Verified g A := by
  rcases output g hw with ⟨h, no⟩ | ⟨A, ok, hv⟩
  · rw [h]
    exact no
  · rw [ok, read_put]
    exact hv

theorem of_read (hw : wellFormed g) {A : Answer} (hr : read (machine (input.put g)) = some A) :
    Verified g A := by
  have h := F1_readback g hw
  rw [hr] at h
  exact h

/-- A canonical input is not needed from the caller if the public
parser has already recognized the input word. -/
theorem parsed {t : Wire.Tape} (h : parse t = some g) :
    Bounds g t.length ∧ (machine t = [false] ↔ impossible g) ∧
      (∀ A, read (machine t) = some A → Verified g A) ∧
      (machine t).length ≤ 4 * (t.length * t.length) + 4 * t.length + 5 := by
  obtain ⟨rfl, hw⟩ := (parse_iff g t).mp h
  exact ⟨bounds g hw, reject_iff g hw, fun _ => of_read g hw, output_length g hw⟩

namespace Verified

variable {g : Instance} {A : Answer} (h : Verified g A)
include h

theorem distinct_edges : (Tape.edgeIDs g A).Nodup :=
  (List.nodup_map_iff Fin.val_injective).mp (by rw [h.edgeIDs]; exact h.edgesDistinct)

theorem distinct_sites : (Tape.siteIDs g A).Nodup :=
  (List.nodup_map_iff Fin.val_injective).mp (by rw [h.siteIDs]; exact h.sitesDistinct)

theorem hard_budget : A.2.length ≤ budget g := by
  rw [← h.siteIDs, List.length_map, ← List.toFinset_card_of_nodup h.distinct_sites]
  exact h.served.2.1

theorem reach (j : Vertex g) (hj : j ∈ customers g) :
    ∃ f ∈ Tape.siteIDs g A, Physical.Reach (network g) (bought g A) f j := by
  obtain ⟨f, hf, path⟩ := h.served.2.2 j (List.mem_toFinset.mpr hj)
  exact ⟨f, List.mem_toFinset.mp hf, path⟩

end Verified
end KSum.Facility.Tape

/-!
# Numbering finite networks and carrying solutions both ways

Any supplied numbering of the vertex names and edge IDs can be used.
Only the candidate-site fees have semantic significance. In particular
nothing is required of the fee function away from that list.
-/

namespace KSum.Facility.Tape

variable {V E : Type}

/-- The arc records, customer names, budget and precision use exactly
the representation already used for the component problem. -/
structure Represents (G : Network V E) (js ws : List V) (c : E → ℚ) (φ : V → ℚ)
    (k a b : ℕ) (g : Instance) extends KSum.Representation G js c k a b (base g) where
  siteList : sites g = ws.map v
  siteFee : ∀ f ∈ ws, fee g (v f) = φ f

section Encode
variable (G : Network V E) (js ws : List V) (c : E → ℚ) (φ : V → ℚ) (k a b : ℕ)
    {n m : ℕ} (u : V ≃ Fin n) (d : E ≃ Fin m)

def feeEntry (i : Fin n) : Fee :=
  ((φ (u.symm i)).num.natAbs, (φ (u.symm i)).den)

abbrev encode : Instance :=
  ⟨n, (KSum.Representation.encode G js c k a b u d).2, ws.map u, List.ofFn (feeEntry φ u)⟩

theorem legal (ha : 0 < a) (hab : a ≤ b) :
    wellFormed (encode G js ws c φ k a b u d) := by
  refine ⟨KSum.Representation.legal G js c k a b u d ha hab, List.length_ofFn, ?_⟩
  intro r hr
  change r ∈ List.ofFn (feeEntry φ u) at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact Rat.den_pos _

theorem record_at (v : V) :
    record (encode G js ws c φ k a b u d) (u v) = ((φ v).num.natAbs, (φ v).den) := by
  change ((List.ofFn (feeEntry φ u))[(u v).val]?).getD (0,1) = _
  rw [List.getElem?_ofFn, dite_eq_left (u v).isLt]
  simp [feeEntry]

def explicit (hc : ∀ e, 0 ≤ c e) (hf : ∀ f ∈ ws, 0 ≤ φ f) :
    Represents G js ws c φ k a b (encode G js ws c φ k a b u d) where
  toRepresentation := KSum.Representation.explicit G js c k a b u d hc
  siteList := rfl
  siteFee v hv := by
    change fee (encode G js ws c φ k a b u d) (u v) = φ v
    rw [fee, record_at]
    dsimp only
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hf v hv))]
    exact Rat.num_div_den _

/-- Existence of a public representation. The two arbitrary equivalences
used to number finite types are not inputs, advice or oracles needed by
the bit-string solver. -/
theorem general [Finite V] [Finite E] (hc : ∀ e, 0 ≤ c e) (hf : ∀ f ∈ ws, 0 ≤ φ f)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ g, wellFormed g ∧ Nonempty (Represents G js ws c φ k a b g) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  exact ⟨_, legal G js ws c φ k a b (Fintype.equivFin V) (Fintype.equivFin E) ha hab,
    ⟨explicit _ _ _ _ _ _ _ _ _ _ hc hf⟩⟩

end Encode

theorem serve_map {X Y : Type} [DecidableEq E] [DecidableEq Y]
    {G : Network V E} {H : Network X Y} (r : Relabel G H)
    {J W O : Finset V} {k : ℕ} {F : Finset E} (h : Served G J W k F O) :
    Served H (J.map r.v.toEmbedding) (W.map r.v.toEmbedding) k
      (F.map r.e.toEmbedding) (O.map r.v.toEmbedding) := by
  refine ⟨Finset.map_subset_map.mpr h.1, (Finset.card_map _).le.trans h.2.1, ?_⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨f, hf, path⟩ := h.2.2 j hj
  exact ⟨r.v f, Finset.mem_map.mpr ⟨f, hf, rfl⟩, r.walk path⟩

namespace Represents

variable [DecidableEq V] [DecidableEq E] {G : Network V E} {js ws : List V}
    {c : E → ℚ} {φ : V → ℚ} {k a b : ℕ} {g : Instance}
    (r : Represents G js ws c φ k a b g)

omit [DecidableEq E] in
theorem customer_set : clients g = js.toFinset.map r.v.toEmbedding := by
  rw [clients, customers, r.terminals]
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]

omit [DecidableEq E] in
theorem candidate_set : candidates g = ws.toFinset.map r.v.toEmbedding := by
  rw [candidates, r.siteList]
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]

theorem forward {F : Finset E} {O : Finset V} (h : Served G js.toFinset ws.toFinset k F O) :
    Served (network g) (clients g) (candidates g) (budget g)
      (F.map r.e.toEmbedding) (O.map r.v.toEmbedding) := by
  rw [r.customer_set, r.candidate_set, budget, r.numbers.1]
  exact serve_map r.toRelabel h

theorem backward {F : Finset (Edge g)} {O : Finset (Vertex g)}
    (h : Served (network g) (clients g) (candidates g) (budget g) F O) :
    Served G js.toFinset ws.toFinset k
      (F.map r.e.symm.toEmbedding) (O.map r.v.symm.toEmbedding) := by
  rw [r.customer_set, r.candidate_set, budget, r.numbers.1] at h
  have sv := serve_map r.toRelabel.inv h
  simp only [Relabel.inv, Relabel.unmap] at sv
  exact sv

omit [DecidableEq E] in
theorem cost_forward (F : Finset E) {O : Finset V} (ho : O ⊆ ws.toFinset) :
    physicalCost (price g) (fee g) (F.map r.e.toEmbedding) (O.map r.v.toEmbedding) =
      physicalCost c φ F O := by
  rw [physicalCost, physicalCost, Finset.sum_map, Finset.sum_map]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i _ => r.price i))
    (Finset.sum_congr rfl (fun f hf => r.siteFee f (List.mem_toFinset.mp (ho hf))))

omit [DecidableEq E] in
theorem cost_backward (F : Finset (Edge g)) {O : Finset (Vertex g)}
    (ho : O ⊆ candidates g) :
    physicalCost c φ (F.map r.e.symm.toEmbedding) (O.map r.v.symm.toEmbedding) =
      physicalCost (price g) (fee g) F O := by
  have sub : O.map r.v.symm.toEmbedding ⊆ ws.toFinset := by
    rw [r.candidate_set] at ho
    exact (Finset.map_subset_map.mpr ho).trans (Relabel.unmap r.v _).le
  have eq := r.cost_forward (F.map r.e.symm.toEmbedding) sub
  rw [show (F.map r.e.symm.toEmbedding).map r.e.toEmbedding = F from Relabel.unmap r.e.symm F,
    show (O.map r.v.symm.toEmbedding).map r.v.toEmbedding = O from Relabel.unmap r.v.symm O] at eq
  exact eq.symm

theorem optimal {F : Finset E} {O : Finset V}
    (h : PhysicalOpt G js.toFinset ws.toFinset c φ k F O) :
    PhysicalOpt (network g) (clients g) (candidates g) (price g) (fee g) (budget g)
      (F.map r.e.toEmbedding) (O.map r.v.toEmbedding) := by
  refine ⟨r.forward h.1, ?_⟩
  intro B U hs
  rw [r.cost_forward F h.1.1, ← r.cost_backward B hs.1]
  exact h.2 _ _ (r.backward hs)

omit [DecidableEq V] [DecidableEq E] in
theorem edge_bill (F : Finset E) :
    (∑ i ∈ F.map r.e.toEmbedding, (price g i : ℝ)) = ∑ i ∈ F, (c i : ℝ) := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun q : ℚ => (q : ℝ)) (r.price i)

omit [DecidableEq E] in
theorem opening_bill {O : Finset V} (ho : O ⊆ ws.toFinset) :
    (∑ i ∈ O.map r.v.toEmbedding, (fee g i : ℝ)) = ∑ i ∈ O, (φ i : ℝ) := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun i hi =>
    congrArg (fun q : ℚ => (q : ℝ)) (r.siteFee i (List.mem_toFinset.mp (ho hi)))

end Represents
end KSum.Facility.Tape

/-!
# End-to-end facility result on a closed binary program

The program is Tape.machine. All statements below refer to the exact
word it emits. Numberings only identify the graph on that word with
the original graph. The resource parameter is the length of the very
same input word; the output-size bound by itself is not a time bound.
-/

namespace KSum.Facility.Tape

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {js ws : List V} {c : E → ℚ} {φ : V → ℚ}
    {k a b : ℕ} {g : Instance}

namespace Represents

variable (r : Represents G js ws c φ k a b g)

def edgeNames (A : Answer) : List E := (edgeIDs g A).map r.e.symm
def siteNames (A : Answer) : List V := (siteIDs g A).map r.v.symm

omit [DecidableEq V] [DecidableEq E] in
private theorem mapped {X Y : Type} [DecidableEq X] [DecidableEq Y] (u : X ≃ Y) (l : List X) :
    (l.map u).toFinset = l.toFinset.map u.toEmbedding := by
  ext y
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]

omit [DecidableEq V] in
theorem edgeNames_set (A : Answer) :
    (r.edgeNames A).toFinset = (bought g A).map r.e.symm.toEmbedding :=
  mapped _ _

omit [DecidableEq E] in
theorem siteNames_set (A : Answer) :
    (r.siteNames A).toFinset = (opened g A).map r.v.symm.toEmbedding :=
  mapped _ _

/-- No auxiliary comparison forest is part of the decoded output. -/
structure Solution (A : Answer) : Prop where
  data : Verified g A
  edgeUnique : (r.edgeNames A).Nodup
  siteUnique : (r.siteNames A).Nodup
  selected : (r.siteNames A).length ≤ k
  feasible : Served G js.toFinset ws.toFinset k
    (r.edgeNames A).toFinset (r.siteNames A).toFinset
  sameCost : physicalCost c φ (r.edgeNames A).toFinset (r.siteNames A).toFinset = cost g A
  attained : ∃ F O, PhysicalOpt G js.toFinset ws.toFinset c φ k F O
  guarantee : ∀ F O, PhysicalOpt G js.toFinset ws.toFinset c φ k F O →
    (physicalCost c φ (r.edgeNames A).toFinset (r.siteNames A).toFinset : ℝ) ≤
      (Real.log 4 + (a : ℝ) / b) * (∑ e ∈ F, (c e : ℝ)) + ∑ f ∈ O, (φ f : ℝ)

theorem solution {A : Answer} (ha : Verified g A) : r.Solution A := by
  have hn : (r.siteNames A).Nodup := ha.distinct_sites.map r.v.symm.injective
  have sv : Served G js.toFinset ws.toFinset k
      (r.edgeNames A).toFinset (r.siteNames A).toFinset := by
    rw [r.edgeNames_set, r.siteNames_set]
    exact r.backward ha.served
  have bill : physicalCost c φ (r.edgeNames A).toFinset (r.siteNames A).toFinset =
      cost g A := by
    rw [r.edgeNames_set, r.siteNames_set]
    exact r.cost_backward _ ha.served.1
  refine ⟨ha, ha.distinct_edges.map r.e.symm.injective, hn,
    by rw [← List.toFinset_card_of_nodup hn]; exact sv.2.1,
    sv, bill, ?_, ?_⟩
  · have all (i : E) : i ∈ (edges g).map r.e.symm :=
      List.mem_map.mpr ⟨r.e i, edge_complete _ _, r.e.symm_apply_apply i⟩
    exact optimum_exists c φ all ⟨_, _, sv⟩
  · intro F O ho
    have h := ha.upper _ _ (r.optimal ho)
    rw [r.edge_bill, r.opening_bill ho.1.1, epsilon, epsNum, epsDen,
      r.numbers.2.1, r.numbers.2.2] at h
    rw [bill]
    exact h

include r in
theorem reject_iff (hw : wellFormed g) :
    machine (input.put g) = [false] ↔ ¬ ∃ F O, Served G js.toFinset ws.toFinset k F O := by
  rw [Tape.reject_iff g hw]
  constructor
  · rintro no ⟨F, O, feasible⟩
    exact no ⟨_, _, r.forward feasible⟩
  · rintro no ⟨F, O, feasible⟩
    exact no ⟨_, _, r.backward feasible⟩

def Solved (out : Wire.Tape) : Prop :=
  (out = [false] ↔ ¬ ∃ F O, Served G js.toFinset ws.toFinset k F O) ∧
  ((out = [false] ∧ ¬ ∃ F O, Served G js.toFinset ws.toFinset k F O) ∨
    ∃ A, out = true :: answerCodec.put A ∧ read out = some A ∧ r.Solution A)

/-- The functional result is unconditional on all well-formed encodings
of the instance, even with an adversarial ordering of the input IDs. -/
theorem solved (hw : wellFormed g) : r.Solved (machine (input.put g)) := by
  refine ⟨r.reject_iff hw, ?_⟩
  rcases output g hw with ⟨hm, _⟩ | ⟨A, hm, ha⟩
  · exact Or.inl ⟨hm, (r.reject_iff hw).mp hm⟩
  · exact Or.inr ⟨A, hm, by rw [hm, read_put], r.solution ha⟩

end Represents

/-- A complete statement at any specified numbering, without an
external graph or pricing oracle. The algorithm receives only bits. -/
theorem F1_tape (G : Network V E) (js ws : List V) (c : E → ℚ) (φ : V → ℚ)
    (k a b : ℕ) {n m : ℕ} (u : V ≃ Fin n) (d : E ≃ Fin m)
    (hc : ∀ e, 0 ≤ c e) (hf : ∀ f ∈ ws, 0 ≤ φ f)
    (ha : 0 < a) (hab : a ≤ b) :
    let x := encode G js ws c φ k a b u d
    let r := explicit G js ws c φ k a b u d hc hf
    let t := input.put x
    wellFormed x ∧ parse t = some x ∧ Bounds x t.length ∧
      r.Solved (machine t) ∧
      (machine t).length ≤ 4 * (t.length * t.length) + 4 * t.length + 5 := by
  intro x r t
  have hw : wellFormed x := legal G js ws c φ k a b u d ha hab
  exact ⟨hw, (parse_iff x t).mpr ⟨rfl, hw⟩, bounds x hw, r.solved hw, output_length x hw⟩

/-- Arbitrary finite vertex and edge types have such an encoding. -/
theorem F1_finite [Finite V] [Finite E] (G : Network V E) (js ws : List V)
    (c : E → ℚ) (φ : V → ℚ) (k a b : ℕ)
    (hc : ∀ e, 0 ≤ c e) (hf : ∀ f ∈ ws, 0 ≤ φ f) (ha : 0 < a) (hab : a ≤ b) :
    ∃ (x : Instance) (r : Represents G js ws c φ k a b x),
      wellFormed x ∧ r.Solved (machine (input.put x)) := by
  obtain ⟨x, hw, ⟨r⟩⟩ := general G js ws c φ k a b hc hf ha hab
  exact ⟨x, r, hw, r.solved hw⟩

end KSum.Facility.Tape
