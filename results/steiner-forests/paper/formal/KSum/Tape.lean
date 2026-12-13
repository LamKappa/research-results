import KSum.LocalSearch

namespace KSum.Bits

def bitLength (n : ℕ) : ℕ := n.log2 + 1

theorem lt_pow_bitLength (n : ℕ) : n < 2 ^ bitLength n := by
  by_cases hn : n = 0
  · subst n
    exact Nat.pow_pos (by decide)
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

end KSum.Bits

/- An explicit external input with no graph, equality or price oracle.
    Vertex and edge counts occupy unary headers, as in an explicit graph.
    Numerical fields (including endpoints) have binary payloads with
    self-delimiting lengths. -/
namespace KSum.Wire

abbrev Tape := List Bool

structure Codec (α : Type) where
  put : α → Tape
  get : Tape → Option (α × Tape)
  roundtrip : ∀ x t, get (put x ++ t) = some (x,t)

def unary (n : ℕ) : Tape := List.replicate n true ++ [false]

def getUnary : Tape → Option (ℕ × Tape)
  | [] => none
  | false :: t => some (0,t)
  | true :: t => (getUnary t).map fun r => (r.1+1,r.2)

theorem getUnary_put (n : ℕ) (t : Tape) :
    getUnary (unary n ++ t) = some (n,t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : unary (n+1) = true :: unary n := by simp [unary,List.replicate_succ]
    rw [he,List.cons_append,getUnary,ih]
    rfl

def fixed : ℕ → ℕ → Tape
  | 0, _ => []
  | d+1, n => decide (n % 2 = 1) :: fixed d (n/2)

def getFixed : ℕ → Tape → Option (ℕ × Tape)
  | 0, t => some (0,t)
  | _+1, [] => none
  | d+1, b :: t => (getFixed d t).map fun r => ((if b then 1 else 0) + 2*r.1,r.2)

theorem getFixed_put (d n : ℕ) (t : Tape) (hn : n < 2 ^ d) :
    getFixed d (fixed d n ++ t) = some (n,t) := by
  induction d generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    subst n
    rfl
  | succ d ih =>
    have hs : n / 2 < 2 ^ d := by
      rw [pow_succ] at hn
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hn
    rw [fixed,List.cons_append,getFixed,ih _ hs]
    simp only [Option.map_some,decide_eq_true_eq,Option.some.injEq,Prod.mk.injEq,and_true]
    split <;> omega

def natCodec : Codec ℕ where
  put n := unary (Bits.bitLength n) ++ fixed (Bits.bitLength n) n
  get t := (getUnary t).bind fun r => getFixed r.1 r.2
  roundtrip n t := by
    rw [List.append_assoc,getUnary_put]
    exact getFixed_put _ _ _ (Bits.lt_pow_bitLength n)

theorem nat_length (n : ℕ) : (natCodec.put n).length = 2 * Bits.bitLength n + 1 := by
  have len (d m : ℕ) : (fixed d m).length = d := by
    induction d generalizing m with
    | zero => rfl
    | succ d ih => simp [fixed, ih]
  simp only [natCodec, unary, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil,len]
  omega

variable {α β : Type}

def Codec.pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  put x := a.put x.1 ++ b.put x.2
  get t := (a.get t).bind fun u => (b.get u.2).map fun v => ((u.1,v.1),v.2)
  roundtrip x t := by
    simp only [List.append_assoc,a.roundtrip,Option.bind_some,b.roundtrip,Option.map_some]

def many (a : Codec α) : ℕ → Tape → Option (List α × Tape)
  | 0, t => some ([],t)
  | n+1, t => (a.get t).bind fun u => (many a n u.2).map fun v => (u.1 :: v.1,v.2)

theorem many_put (a : Codec α) (l : List α) (t : Tape) :
    many a l.length (l.flatMap a.put ++ t) = some (l,t) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.length_cons, List.flatMap_cons,List.append_assoc,many,a.roundtrip,
      Option.bind_some,ih,Option.map_some]

def Codec.list (a : Codec α) : Codec (List α) where
  put l := unary l.length ++ l.flatMap a.put
  get t := (getUnary t).bind fun r => many a r.1 r.2
  roundtrip l t := by
    rw [List.append_assoc,getUnary_put]
    exact many_put a l t

def idCodec (n : ℕ) : Codec (Fin n) where
  put x := natCodec.put x.val
  get t := (natCodec.get t).bind fun r =>
    if h : r.1 < n then some (⟨r.1,h⟩, r.2) else none
  roundtrip x t := by
    simp [natCodec.roundtrip, x.isLt]

/-- In the public graph representation parallel edges are separate positions in
    the edge list. A weight is given by its unreduced numerator/denominator. -/
abbrev Arc (n : ℕ) := (Fin n × Fin n) × ℕ × ℕ
abbrev Data (n : ℕ) := List (Arc n) × List (Fin n) × ℕ × ℕ × ℕ
abbrev Instance := (n : ℕ) × Data n

def dataCodec (n : ℕ) : Codec (Data n) :=
  let v := idCodec n
  let rat := natCodec.pair natCodec
  let arc := (v.pair v).pair rat
  arc.list.pair (v.list.pair (natCodec.pair rat))

def input : Codec Instance where
  put g := unary g.1 ++ (dataCodec g.1).put g.2
  get t := (getUnary t).bind fun u =>
    ((dataCodec u.1).get u.2).map fun r => (⟨u.1,r.1⟩,r.2)
  roundtrip g t := by
    obtain ⟨n,z⟩ := g
    simp only [List.append_assoc,getUnary_put,Option.bind_some,Codec.roundtrip,Option.map_some]

variable (g : Instance)

def graph : Network (Fin g.1) (Fin g.2.1.length) :=
  ⟨fun i => (g.2.1.get i).1⟩

def num (i : Fin g.2.1.length) := (g.2.1.get i).2.1
def den (i : Fin g.2.1.length) := (g.2.1.get i).2.2
def price (i : Fin g.2.1.length) := (num g i : ℚ) / den g i
def terminals := g.2.2.1
def quota := g.2.2.2.1
def epsNum := g.2.2.2.2.1
def epsDen := g.2.2.2.2.2
def vertices := List.finRange g.1
def edges := List.finRange g.2.1.length

def wellFormed : Prop :=
    0 < epsNum g ∧ epsNum g ≤ epsDen g ∧ ∀ i, 0 < den g i

def evaluate := solve (graph g) (edges g) (price g) (vertices g) (terminals g)
    (quota g) (epsNum g) (epsDen g)

/-- Serializing a rational keeps its sign, magnitude and positive denominator. -/
abbrev Fraction := ℕ × ℕ × ℕ
def fraction (r : ℚ) : Fraction :=
  (if r.num < 0 then 1 else 0, r.num.natAbs, r.den)

def interpret (f : Fraction) : ℚ :=
  (if f.1 = 1 then -(f.2.1:ℚ) else (f.2.1:ℚ)) / (f.2.2:ℚ)

theorem interpret_fraction (r : ℚ) : interpret (fraction r) = r := by
  have hh : (if (if r.num < 0 then (1:ℕ) else 0) = 1 then
        -(r.num.natAbs:ℚ) else (r.num.natAbs:ℚ)) = (r.num:ℚ) := by
    by_cases hr : r.num < 0
    · simp only [ite_eq_left hr,ite_true]
      have eq : -(r.num.natAbs:ℤ) = r.num := by omega
      simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun i : ℤ => (i : ℚ)) eq
    · simp only [ite_eq_right hr,Nat.zero_ne_one,ite_false]
      have eq : (r.num.natAbs:ℤ) = r.num := by omega
      simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i : ℚ)) eq
  unfold interpret fraction
  dsimp only
  rw [hh]
  exact Rat.num_div_den r

abbrev Answer := List ℕ × Fraction × List (Fraction × List ℕ)
def answerCodec : Codec Answer :=
  let f := natCodec.pair (natCodec.pair natCodec)
  natCodec.list.pair (f.pair (f.pair natCodec.list).list)

def serialize (F : List (Fin g.2.1.length)) (c : Cert.Chain (Fin g.1)) : Answer :=
  (F.map Fin.val, fraction (c.valueQ (terminals g).toFinset (quota g)),
   (c.records (terminals g)).map fun row => (fraction row.1,row.2.map Fin.val))

/-- The solver returns a failure bit or a success bit followed by the
    complete edge ID list, value, weights and partition label vectors. -/
def run : Tape :=
  match evaluate g with
  | none => [false]
  | some (F,c) => true :: answerCodec.put (serialize g F c)

def machine (t : Tape) : Tape :=
  match input.get t with
  | some (d,[]) => run d
  | _ => []

theorem input_roundtrip : input.get (input.put g) = some (g,[]) := by
  simpa using input.roundtrip g []

theorem machine_read : machine (input.put g) = run g := by
  rw [machine,input_roundtrip]

/-- Full functional contract on binary encodings. No target partition,
    pricing tables, certificate, or optimum are supplied to the program. -/
theorem K1_tape (hw : wellFormed g) :
    let T := (terminals g).toFinset
    let k := quota g
    let ε := (epsNum g : ℝ) / epsDen g
    (machine (input.put g) = [false] ∧
      ¬ ∃ F, Physical.Forest (graph g) F ∧ Physical.Quota (graph g) F T k) ∨
    ∃ F c payload,
      machine (input.put g) = true :: payload ∧
      answerCodec.get payload = some (serialize g F c,[]) ∧
      Correct (graph g) (price g) T k ε F c ∧
      (serialize g F c).1.Nodup ∧
      interpret (serialize g F c).2.1 = c.valueQ T k ∧
      (serialize g F c).2.2.length ≤ T.card - k := by
  have hp (i) : 0 ≤ price g i :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hs := K1 (graph g) (edges g) (price g) (vertices g) (terminals g)
    (quota g) (epsNum g) (epsDen g) hp (List.mem_finRange ·) (List.mem_finRange ·)
    hw.1 hw.2.1
  dsimp only
  rw [machine_read]
  cases heq : solve (graph g) (edges g) (price g) (vertices g) (terminals g)
      (quota g) (epsNum g) (epsDen g) with
  | none =>
    rw [heq] at hs
    exact Or.inl ⟨by simp only [run,evaluate,heq],hs⟩
  | some val =>
    obtain ⟨F,c⟩ := val
    rw [heq] at hs
    change Correct (graph g) (price g) (terminals g).toFinset (quota g)
      ((epsNum g:ℝ)/epsDen g) F c at hs
    refine Or.inr ⟨F,c,answerCodec.put (serialize g F c),by simp only [run,evaluate,heq],
      by simpa using answerCodec.roundtrip (serialize g F c) [],hs,
      hs.nodup.map Fin.val_injective, interpret_fraction _,?_⟩
    simpa only [serialize,List.length_map] using
      (Cert.Chain.records_spec hs.chain (terminals g)).1

end KSum.Wire
