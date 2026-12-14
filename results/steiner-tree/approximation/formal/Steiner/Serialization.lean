import Steiner.GraphTime
import Steiner.SiteFormat

/-!
# Transparent word operations for the public binary codecs

All programs here use lists of booleans with the ordinary BT encoding.
The numerical value of an input field is never used as a loop bound.
Only a unary count or the number of binary digits controls an iteration.
-/

namespace KSum.BT.Words
open Wire (Tape unary fixed)

theorem bits_size (t : Tape) : size t ≤ 8*t.length + 2 := by
  induction t with
  | nil => exact le_rfl
  | cons x t ih =>
    have h : size x ≤ 6 := D.width_flag x
    rw [size_cons, List.length_cons]
    omega

theorem unary_length (n : ℕ) : (unary n).length = n + 1 := by simp [Wire.unary]

theorem fixed_length (d n : ℕ) : (fixed d n).length = d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp [fixed, ih]

private def splitStep (b : Bool) (r : ℕ × Tape × Tape) : ℕ × Tape × Tape :=
  (if b then r.1+1 else 0, if b then r.2.1 else r.2.2, b :: r.2.2)

private def scan (s : Tape) := s.foldr splitStep (0,[],[])

private theorem scan_bound (s : Tape) :
    (scan s).1 ≤ s.length ∧ (scan s).2.1.length ≤ s.length ∧ (scan s).2.2 = s := by
  induction s with
  | nil => exact ⟨le_rfl, le_rfl, rfl⟩
  | cons b s ih =>
    change (splitStep b (scan s)).1 ≤ _ ∧ (splitStep b (scan s)).2.1.length ≤ _ ∧
      (splitStep b (scan s)).2.2 = _
    cases b <;> simp [splitStep, ih.2.2]
    omega

private theorem scan_unary (n : ℕ) (t : Tape) :
    (scan (unary n ++ t)).1 = n ∧ (scan (unary n ++ t)).2.1 = t := by
  induction n with
  | zero => exact ⟨rfl, (scan_bound t).2.2⟩
  | succ n ih =>
    have eq : unary (n+1) ++ t = true :: (unary n ++ t) := by
      simp [unary, List.replicate_succ]
    rw [eq]
    exact ⟨congrArg Nat.succ ih.1, ih.2⟩

variable {Γ : Scope} {n : Γ.I → ℕ} {l r : Γ.I → Tape}

/-- Count the unary prefix and preserve the full remaining bit string. -/
theorem read_unary (s : Fast Γ (fun i => unary (n i) ++ r i)) :
    Fast Γ n ∧ Small Γ n ∧ Fast Γ r := by
  let xs := fun i => unary (n i) ++ r i
  have cap : Fast.SuffixBound Γ xs (fun _ => (0,[],[])) (fun _ => splitStep) := by
    refine ⟨_, (s.listLength.scale 20).plus 20, ?_⟩
    intro i t ht
    change size (scan t) ≤ 20*(xs i).length + 20
    obtain ⟨a, b, e⟩ := scan_bound t
    have c := bits_size (scan t).2.1
    have d := bits_size t
    have m := bitLength_le (scan t).1
    have hl := ht.length_le
    rw [← Prod.eta (scan t), size_pair, size_nat, ← Prod.eta (scan t).2, size_pair, e]
    omega
  have calcScan : Fast Γ (fun i => scan (xs i)) := by
    apply s.foldr (Fast.const (0,[],[])) (fun _ => splitStep) cap
    intro Δ u b a hb ha _ _
    exact (hb.cond (ha.fst.nadd (Fast.const 1)) (Fast.const 0)).pair
      ((hb.cond ha.snd.fst ha.snd.snd).pair (hb.cons ha.snd.snd))
  refine ⟨calcScan.fst.congr fun i => (scan_unary _ _).1, s.listLength.mono ?_,
    calcScan.snd.fst.congr fun i => (scan_unary _ _).2⟩
  intro i
  rw [List.length_append, unary_length]
  omega

theorem write_unary (hn : Fast Γ n) (sn : Small Γ n) :
    Fast Γ (fun i => unary (n i)) := by
  refine hn.iter sn (fun _ j => unary j) (Fast.const [false]) ?_ ?_
  · refine ⟨_, (sn.scale 8).plus 10, ?_⟩
    intro i j hj
    have h := bits_size (unary j)
    rw [unary_length] at h
    dsimp only
    omega
  · intro Δ u j _ _ hx
    exact ((Fast.const true).cons hx).congr fun i => by simp [unary, List.replicate_succ]

/-- Split two concatenated bit strings using just the first length. -/
theorem cut (t : Fast Γ (fun i => l i ++ r i)) (hl : Fast Γ (fun i => (l i).length)) :
    Fast Γ l ∧ Fast Γ r := by
  let a := fun i j => ((l i).take j, (l i).drop j ++ r i)
  have sn : Small Γ (fun i => (l i).length) :=
    t.listLength.mono fun i => by rw [List.length_append]; omega
  have start : Fast Γ (fun i => a i 0) := Fast.nil.pair t
  have cap : Fast.IterBound Γ (fun i => (l i).length) a := by
    refine ⟨_, t.space.plus 4, ?_⟩
    intro i j _
    have e := size_append ((l i).take j) ((l i).drop j ++ r i)
    rw [← List.append_assoc, List.take_append_drop] at e
    simp only [a, size_pair]
    omega
  have run : Fast Γ (fun i => a i (l i).length) := by
    refine hl.iter sn a start cap ?_
    intro Δ u j _ hj s
    let b := fun i => (l (u i))[j i]'(hj i)
    have hmem (i) : (a (u i) (j i)).2 = b i :: (a (u i) (j i+1)).2 := by
      simp only [a, List.drop_eq_getElem_cons (hj i), List.cons_append, b]
    have hx : Fast Δ b := by
      apply s.snd.apply_op .fst
      intro i
      rw [hmem]
      rfl
    refine ((s.fst.append hx.singleton).pair s.snd.tail).congr ?_
    intro i
    rw [hmem]
    exact Prod.ext (List.take_succ_eq_append_getElem (hj i)).symm rfl
  exact ⟨run.fst.congr (fun _ => List.take_length),
    run.snd.congr (fun i => by simp [a])⟩

private def digit (b : Bool) (a : ℕ) : ℕ := (if b then 1 else 0) + 2*a

private theorem digit_lt (s : Tape) : s.foldr digit 0 < 2^s.length := by
  induction s with
  | nil => decide
  | cons b s ih =>
    rw [List.foldr_cons, List.length_cons, pow_succ, digit]
    split <;> omega

private theorem digit_eq {d x : ℕ} (h : x < 2^d) : (fixed d x).foldr digit 0 = x := by
  induction d generalizing x with
  | zero => simp at h; exact h.symm
  | succ d ih =>
    rw [pow_succ] at h
    have hs : x / 2 < 2^d := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    rw [fixed, List.foldr_cons, ih hs, digit]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem read_fixed {d : Γ.I → ℕ} (h : ∀ i, n i < 2 ^ d i)
    (s : Fast Γ (fun i => fixed (d i) (n i))) : Fast Γ n := by
  have cap : Fast.SuffixBound Γ (fun i => fixed (d i) (n i)) (fun _ => 0) (fun _ => digit) := by
    refine ⟨_, (s.listLength.scale 2).plus 5, ?_⟩
    intro i t ht
    have hlen := ht.length_le
    dsimp only at hlen ⊢
    have bl : Bits.bitLength (t.foldr digit 0) ≤ t.length+1 := by
      by_cases hz : t.foldr digit 0 = 0
      · rw [hz]
        exact Nat.succ_pos _
      · exact Nat.succ_le_succ ((Nat.log2_lt hz).mpr (digit_lt t)).le
    rw [size_nat]
    omega
  refine (s.foldr (Fast.const 0) (fun _ => digit) cap ?_).congr (fun i => digit_eq (h i))
  intro Δ u x y hx hy _ _
  exact (hx.cond (Fast.const 1) (Fast.const 0)).nadd ((Fast.const 2).nmul hy)

theorem read_nat (s : Fast Γ (fun i => Wire.natCodec.put (n i) ++ r i)) :
    Fast Γ n ∧ Fast Γ r := by
  have t : Fast Γ (fun i => unary (Bits.bitLength (n i)) ++
      (fixed (Bits.bitLength (n i)) (n i) ++ r i)) := by
    exact s.congr fun i => List.append_assoc ..
  obtain ⟨hlen, _, hbits⟩ := read_unary t
  obtain ⟨hl, hr⟩ := cut hbits (hlen.congr fun i => (fixed_length _ _).symm)
  exact ⟨read_fixed (fun _ => Bits.lt_pow_bitLength _) hl, hr⟩

private theorem snoc_digit (d x : ℕ) :
    fixed (d+1) x = fixed d x ++ [decide (x / 2^d % 2 = 1)] := by
  induction d generalizing x with
  | zero => simp [fixed]
  | succ d ih =>
    rw [fixed, ih, fixed, List.cons_append, Nat.div_div_eq_div_mul, pow_succ']

theorem write_fixed {d : Γ.I → ℕ} (hn : Fast Γ n) (hd : Fast Γ d) (sd : Small Γ d) :
    Fast Γ (fun i => fixed (d i) (n i)) := by
  let acc := fun i j => (n i / 2^j, fixed j (n i))
  have start : Fast Γ (fun i => acc i 0) := by
    exact (hn.pair (Fast.const ([] : Tape))).congr fun i => by simp [acc, fixed]
  have cap : Fast.IterBound Γ d acc := by
    refine ⟨_, (hn.space.add (sd.scale 8)).plus 4, ?_⟩
    intro i j hj
    have hs : size (n i / 2^j) ≤ size (n i) := by
      rw [size_nat, size_nat]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (WordOps.bitLength_mono
        (Nat.div_le_self _ _))) _
    have hb := bits_size (fixed j (n i))
    rw [fixed_length] at hb
    simp only [acc, size_pair]
    omega
  have run : Fast Γ (fun i => acc i (d i)) := by
    refine hd.iter sd acc start cap ?_
    intro Δ u j _ _ z
    have low := (z.fst.nmod (Fast.const 2)).eq (Fast.const 1)
    refine ((z.fst.ndiv (Fast.const 2)).pair (z.snd.append low.singleton)).congr ?_
    intro i
    simp only [acc, snoc_digit, Nat.div_div_eq_div_mul, pow_succ]
  exact run.snd

theorem write_nat (hn : Fast Γ n) : Fast Γ (fun i => Wire.natCodec.put (n i)) := by
  have sd : Small Γ (fun i => Bits.bitLength (n i)) :=
    hn.space.mono fun i => by rw [size_nat]; omega
  exact (write_unary hn.bits sd).append (write_fixed hn hn.bits sd)

end KSum.BT.Words

/-!
# Products and counted lists of public words

The read theorem is a prefix theorem. Its premise supplies only a
program for the input bits. Values and unread suffixes are specification
variables; the resulting programs recover both from that same input.
-/

namespace KSum.BT.Words
open Wire (Tape Codec)

structure Efficient (Γ : Scope) {A : Γ.I → Type} [∀ i, Enc (A i)]
    (c : ∀ i, Codec (A i)) : Prop where
  compact : ∃ k : ℕ, ∀ i x, size x ≤ k * (((c i).put x).length + 1)
  read : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)) (t : Δ.I → Tape),
    Fast Δ (fun i => (c (u i)).put (x i) ++ t i) → Fast Δ x ∧ Fast Δ t
  write : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)),
    Fast Δ x → Fast Δ (fun i => (c (u i)).put (x i))

namespace Efficient
variable {Γ : Scope} {A B : Γ.I → Type} [∀ i, Enc (A i)] [∀ i, Enc (B i)]
    {a : ∀ i, Codec (A i)} {b : ∀ i, Codec (B i)}

theorem nat (Γ : Scope) : Efficient Γ (fun _ => Wire.natCodec) := by
  refine ⟨⟨2, fun i x => ?_⟩, fun _ _ _ s => read_nat s, fun _ _ h => write_nat h⟩
  rw [size_nat, Wire.nat_length]
  omega

theorem fin (n : Γ.I → ℕ) : Efficient Γ (fun i => Wire.idCodec (n i)) := by
  refine ⟨⟨2, ?_⟩, ?_, ?_⟩
  · intro i x
    exact (show size x.val ≤ 2 * ((Wire.natCodec.put x.val).length+1) from by
      rw [size_nat, Wire.nat_length]; omega)
  · intro Δ u x t s
    obtain ⟨h, ht⟩ := read_nat (n := fun i => (x i).val) (r := t) s
    exact ⟨Fast.fin h, ht⟩
  · intro Δ u x h
    exact write_nat h.val

theorem pair (ca : Efficient Γ a) (cb : Efficient Γ b) :
    Efficient Γ (fun i => (a i).pair (b i)) := by
  obtain ⟨k, hk⟩ := ca.compact
  obtain ⟨l, hl⟩ := cb.compact
  refine ⟨⟨k+l+2, ?_⟩, ?_, ?_⟩
  · intro i x
    have ha := hk i x.1
    have hb := hl i x.2
    rw [← Prod.eta x, size_pair]
    simp only [Wire.Codec.pair, List.length_append, Nat.add_mul, Nat.mul_add] at ha hb ⊢
    omega
  · intro Δ u x t s
    have eq : Fast Δ (fun i => (a (u i)).put (x i).1 ++ ((b (u i)).put (x i).2 ++ t i)) :=
      s.congr fun _ => List.append_assoc ..
    obtain ⟨ha, tail⟩ := ca.read u _ _ eq
    obtain ⟨hb, rest⟩ := cb.read u _ _ tail
    exact ⟨ha.pair hb, rest⟩
  · intro Δ u x h
    exact (ca.write u _ h.fst).append (cb.write u _ h.snd)

private theorem list_compact {X : Type} [Enc X] (c : Codec X) (k : ℕ)
    (small : ∀ x, size x ≤ k * ((c.put x).length + 1)) (xs : List X) :
    size xs ≤ (k+2) * ((c.list.put xs).length + 1) := by
  have bound (l : List X) :
      size l ≤ (k+2)*(l.length+(l.flatMap c.put).length) + 2 := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx := small x
      simp only [List.length_cons, List.flatMap_cons, List.length_append, size_cons,
        Nat.add_mul, Nat.mul_add] at ih hx ⊢
      omega
  have hx := bound xs
  simp only [Wire.Codec.list, List.length_append, unary_length, Nat.add_mul, Nat.mul_add] at hx ⊢
  omega

private def split {X : Type} (c : Codec X) (xs : List X) (t : Tape) (j : ℕ) :=
  (xs.take j, (xs.drop j).flatMap c.put ++ t)

private theorem split_width {X : Type} [Enc X] (c : Codec X) (xs : List X) (t : Tape) (j : ℕ) :
    size (split c xs t j) ≤ 2 + size xs + size (xs.flatMap c.put ++ t) := by
  have hs : (xs.drop j).flatMap c.put ++ t <:+ xs.flatMap c.put ++ t :=
    ⟨(xs.take j).flatMap c.put, by
      rw [← List.append_assoc, ← List.flatMap_append, List.take_append_drop]⟩
  exact Nat.add_le_add (Nat.add_le_add_left (size_prefix (List.take_prefix j xs)) _) (size_suffix hs)

theorem list (ca : Efficient Γ a) : Efficient Γ (fun i => (a i).list) := by
  obtain ⟨k, hk⟩ := ca.compact
  have small (i : Γ.I) (l : List (A i)) := list_compact _ k (hk i) l
  refine ⟨⟨k+2, small⟩, ?_, ?_⟩
  · intro Δ u xs t s
    have reassociate : Fast Δ (fun i => Wire.unary (xs i).length ++
        ((xs i).flatMap (a (u i)).put ++ t i)) := s.congr fun _ => List.append_assoc ..
    obtain ⟨len, cheap, buf⟩ := read_unary reassociate
    let acc := fun i => split (a (u i)) (xs i) (t i)
    have sizeXs : Small Δ (fun i => size (xs i)) := by
      refine ((s.listLength.plus 1).scale (k+2)).mono ?_
      intro i
      rw [List.length_append]
      exact (small _ _).trans (Nat.mul_le_mul_left _ (by omega))
    have cap : Fast.IterBound Δ (fun i => (xs i).length) acc :=
      ⟨_, ((Poly.const 2).add sizeXs).add buf.space, fun i j _ => split_width _ _ _ _⟩
    have run : Fast Δ (fun i => acc i (xs i).length) := by
      refine len.iter cheap acc (Fast.nil.pair buf) cap ?_
      intro Θ v j _ hj hz
      let x := fun i => (xs (v i))[j i]'(hj i)
      let tail := fun i => (acc (v i) (j i+1)).2
      have contents : Fast Θ (fun i => (a (u (v i))).put (x i) ++ tail i) := by
        refine hz.snd.congr ?_
        intro i
        simp only [x, tail, acc, split, List.drop_eq_getElem_cons (hj i),
          List.flatMap_cons, List.append_assoc]
      obtain ⟨hx, rest⟩ := ca.read (u.comp v) x tail contents
      refine ((hz.fst.append hx.singleton).pair rest).congr ?_
      intro i
      exact Prod.ext (List.take_succ_eq_append_getElem (hj i)).symm rfl
    exact ⟨run.fst.congr fun _ => List.take_length,
      run.snd.congr (fun i => by simp [acc, split])⟩
  · intro Δ u xs h
    exact (write_unary h.length h.listLength).append
      (h.flatMap (fun i => (a (u i)).put) (fun v x hx _ => ca.write (u.comp v) x hx))

theorem readAlone (c : Efficient Γ a) {x : ∀ i, A i}
    (h : Fast Γ (fun i => (a i).put (x i))) : Fast Γ x :=
  (c.read (Sub.ident Γ) x (fun _ => []) (h.congr fun _ => (List.append_nil _).symm)).1

theorem encode (c : Efficient Γ a) {x : ∀ i, A i} (h : Fast Γ x) :
    Fast Γ (fun i => (a i).put (x i)) := c.write (Sub.ident Γ) x h

end Efficient
end KSum.BT.Words

/-!
# Both input formats, including uniform access to the numbered graph

Programs start with one encoded list of raw bits. Neither the vertex
count nor an arc, site or price table is part of their environment.
Dependent types specify ranges, and Fin values use only their number.
-/

namespace KSum.BT.Words

variable {Γ : Scope}

abbrev inputScope {I : Type} (bits : I → Wire.Tape) (base : I → ℕ)
    (s : Poly base (fun i => (bits i).length)) : Scope where
  I := I
  n := base
  input := fun i => put (bits i)
  space := ((s.scale 8).plus 2).mono fun i => bits_size (bits i)

theorem input_fast {I : Type} (bits : I → Wire.Tape) (base : I → ℕ)
    (s : Poly base (fun i => (bits i).length)) :
    Fast (inputScope bits base s) bits := Raw.input _

theorem kData (n : Γ.I → ℕ) :
    Efficient Γ (fun i => Wire.dataCodec (n i)) := by
  have id := Efficient.fin (Γ := Γ) n
  have num := Efficient.nat Γ
  have frac := num.pair num
  exact ((id.pair id).pair frac).list.pair (id.list.pair (num.pair frac))

theorem fData (n : Γ.I → ℕ) :
    Efficient Γ (fun i => Facility.Tape.dataCodec (n i)) := by
  have num := Efficient.nat Γ
  exact (kData (Γ := Γ) n).pair ((Efficient.fin n).list.pair (num.pair num).list)

theorem kInput {g : Γ.I → Wire.Instance} (s : Fast Γ (fun i => Wire.input.put (g i))) :
    Fast Γ (fun i => (g i).1) ∧ Small Γ (fun i => (g i).1) ∧
    Fast Γ (fun i => (g i).2) := by
  let n := fun i => (g i).1
  obtain ⟨hv, hs, body⟩ := read_unary (n := n)
    (r := fun i => (Wire.dataCodec (n i)).put (g i).2) s
  exact ⟨hv, hs, (kData (Γ := Γ) n).readAlone body⟩

theorem fInput {g : Γ.I → Facility.Tape.Instance}
    (s : Fast Γ (fun i => Facility.Tape.input.put (g i))) :
    Fast Γ (fun i => (g i).1) ∧ Small Γ (fun i => (g i).1) ∧
    Fast Γ (fun i => (g i).2) := by
  let n := fun i => (g i).1
  obtain ⟨hv, hs, body⟩ := read_unary (n := n)
    (r := fun i => (Facility.Tape.dataCodec (n i)).put (g i).2) s
  exact ⟨hv, hs, (fData (Γ := Γ) n).readAlone body⟩

section Table
variable {A : Γ.I → Type} [∀ i, Enc (A i)] {xs : ∀ i, List (A i)} {n : Γ.I → ℕ}

/-- A table lookup may use a sequential scan through all earlier rows. -/
theorem skip (hs : Fast Γ xs) (hn : Fast Γ n) (sn : Small Γ n) :
    Fast Γ (fun i => (xs i).drop (n i)) := by
  refine hn.iter sn (fun i j => (xs i).drop j) hs ?_ ?_
  · exact ⟨_, hs.space, fun _ _ _ => size_suffix (List.drop_suffix ..)⟩
  · intro Δ u j _ _ z
    exact z.tail.congr fun _ => List.tail_drop

theorem lookup (hs : Fast Γ xs) (hn : Fast Γ n) (sn : Small Γ n) :
    Fast Γ (fun i => (xs i)[n i]?) :=
  (skip hs hn sn).head?.congr fun _ => List.head?_drop

theorem index (hs : Fast Γ xs) {e : ∀ i, Fin (xs i).length} (he : Fast Γ e) :
    Fast Γ (fun i => (xs i).get (e i)) := by
  have sn : Small Γ (fun i => (e i).val) := hs.listLength.mono fun i => (e i).isLt.le
  apply (skip hs he.val sn).apply_op .fst
  intro i
  rw [List.drop_eq_getElem_cons (e i).isLt]
  rfl

end Table

structure KFields (Γ : Scope) (g : Γ.I → Wire.Instance) : Prop where
  vertices : Fast Γ (fun i => Wire.vertices (g i))
  edges : Fast Γ (fun i => Wire.edges (g i))
  terminals : Fast Γ (fun i => Wire.terminals (g i))
  quota : Fast Γ (fun i => Wire.quota (g i))
  epsNum : Fast Γ (fun i => Wire.epsNum (g i))
  epsDen : Fast Γ (fun i => Wire.epsDen (g i))
  graph : GraphData Γ (fun i => Wire.graph (g i)) (fun i => Wire.price (g i))

theorem kFields_of_data {g : Γ.I → Wire.Instance}
    (hv : Fast Γ (fun i => (g i).1)) (sv : Small Γ (fun i => (g i).1))
    (h : Fast Γ (fun i => (g i).2)) :
    KFields Γ g := by
  refine ⟨hv.finRange sv, h.fst.length.finRange h.fst.listLength, h.snd.fst, h.snd.snd.fst,
    h.snd.snd.snd.fst, h.snd.snd.snd.snd, ?_⟩
  constructor
  · intro Δ u e he
    exact (index (h.fst.via u) he).fst
  · intro Δ u e he
    have p := (index (h.fst.via u) he).snd
    exact p.fst.cast.qdiv p.snd.cast

theorem kFields {g : Γ.I → Wire.Instance} (s : Fast Γ (fun i => Wire.input.put (g i))) :
    KFields Γ g := by
  obtain ⟨hv,sv,h⟩ := kInput s
  exact kFields_of_data hv sv h

structure FFields (Γ : Scope) (g : Γ.I → Facility.Tape.Instance) : Prop where
  vertices : Fast Γ (fun i => Facility.Tape.vertices (g i))
  edges : Fast Γ (fun i => Facility.Tape.edges (g i))
  customers : Fast Γ (fun i => Facility.Tape.customers (g i))
  sites : Fast Γ (fun i => Facility.Tape.sites (g i))
  budget : Fast Γ (fun i => Facility.Tape.budget (g i))
  epsNum : Fast Γ (fun i => Facility.Tape.epsNum (g i))
  epsDen : Fast Γ (fun i => Facility.Tape.epsDen (g i))
  graph : GraphData Γ (fun i => Facility.Tape.network (g i)) (fun i => Facility.Tape.price (g i))
  fee : ∀ {Δ : Scope} (u : Sub Δ Γ) (v : ∀ i, Facility.Tape.Vertex (g (u i))),
    Fast Δ v → Fast Δ (fun i => Facility.Tape.fee (g (u i)) (v i))

theorem fFields {g : Γ.I → Facility.Tape.Instance}
    (s : Fast Γ (fun i => Facility.Tape.input.put (g i))) : FFields Γ g := by
  obtain ⟨hv,sv,h⟩ := fInput s
  have base := kFields_of_data (g := fun i => Facility.Tape.base (g i)) hv sv h.fst
  refine ⟨base.vertices, base.edges, base.terminals, h.snd.fst, base.quota, base.epsNum,
    base.epsDen, base.graph, ?_⟩
  intro Δ u v hval
  have small : Small Δ (fun i => (v i).val) := (sv.down u).mono fun i => (v i).isLt.le
  have q := (lookup (h.snd.snd.via u) hval.val small).getD (Fast.const (0,1))
  exact q.fst.cast.qdiv q.snd.cast

theorem FFields.siteTest {g : Γ.I → Facility.Tape.Instance} (s : FFields Γ g)
    {Δ : Scope} (u : Sub Δ Γ) {v : ∀ i, Facility.Tape.Vertex (g (u i))}
    (hv : Fast Δ v) :
    Fast Δ (fun i => decide (v i ∈ Facility.Tape.sites (g (u i)))) :=
  (s.sites.via u).mem hv

theorem FFields.siteFees {g : Γ.I → Facility.Tape.Instance} (s : FFields Γ g)
    {Δ : Scope} (u : Sub Δ Γ) {v : ∀ i, Facility.Tape.Vertex (g (u i))}
    (hv : Fast Δ v) :
    Fast Δ (fun i => Facility.feesOn (Facility.Tape.sites (g (u i)))
      (Facility.Tape.fee (g (u i))) (v i)) :=
  Fast.ite (s.siteTest u hv) (s.fee u v hv) (Fast.const 0)

end KSum.BT.Words

/-!
# Serializing the two answer formats

The component-count answer includes the complete dual information:
its value, all masses and every partition row in the original terminal
order. The facility answer contains only the two lists of original IDs.
-/

namespace KSum.BT.Words
variable {Γ : Scope}

def framed {A : Type} (c : Wire.Codec A) : Option A → Wire.Tape
  | none => [false]
  | some a => true :: c.put a

theorem write_option {A : Γ.I → Type} [∀ i, Enc (A i)] {c : ∀ i, Wire.Codec (A i)}
    (hc : Efficient Γ c) {x : ∀ i, Option (A i)} (hx : Fast Γ x) :
    Fast Γ (fun i => framed (c i) (x i)) := by
  apply hx.optionCases
  · intro Δ u hn
    exact (Fast.const [false]).congr fun i => by rw [hn i]; rfl
  · intro Δ u a ha he
    exact ((Fast.const true).cons (hc.write u a ha)).congr fun i => by rw [he i]; rfl

theorem kAnswer (Γ : Scope) : Efficient Γ (fun _ => Wire.answerCodec) := by
  have n := Efficient.nat Γ
  have f := n.pair (n.pair n)
  exact n.list.pair (f.pair (f.pair n.list).list)

theorem fAnswer (Γ : Scope) : Efficient Γ (fun _ => Facility.Tape.answerCodec) :=
  (Efficient.nat Γ).list.pair (Efficient.nat Γ).list

theorem vals {n : Γ.I → ℕ} {xs : ∀ i, List (Fin (n i))} (h : Fast Γ xs) :
    Fast Γ (fun i => (xs i).map Fin.val) :=
  h.of_put fun i => (put_map (l := xs i) (f := Fin.val) (fun _ _ => rfl)).symm

theorem fraction {q : Γ.I → ℚ} (h : Fast Γ q) : Fast Γ (fun i => Wire.fraction (q i)) :=
  (Fast.ite h.negTest (Fast.const 1) (Fast.const 0)).pair (h.num.pair h.den)

abbrev KResult (g : Wire.Instance) :=
  List (Fin g.2.1.length) × ℚ × List (ℚ × List (Fin g.1))

def kPayload (g : Wire.Instance) : Option (KResult g) :=
  (Wire.evaluate g).map fun z =>
    (z.1, z.2.valueQ (Wire.terminals g).toFinset (Wire.quota g), z.2.records (Wire.terminals g))

def kSerialize (g : Wire.Instance) (x : KResult g) : Wire.Answer :=
  (x.1.map Fin.val, Wire.fraction x.2.1,
    x.2.2.map fun z => (Wire.fraction z.1, z.2.map Fin.val))

theorem kRealize {g : Γ.I → Wire.Instance} {x : ∀ i, KResult (g i)} (h : Fast Γ x) :
    Fast Γ (fun i => kSerialize (g i) (x i)) :=
  (vals h.fst).pair ((fraction h.snd.fst).pair
    (h.snd.snd.map (fun _ z => (Wire.fraction z.1, z.2.map Fin.val))
      (fun _ _ hz _ => (fraction hz.fst).pair (vals hz.snd))))

theorem k_word (g : Wire.Instance) :
    framed Wire.answerCodec ((kPayload g).map (kSerialize g)) = Wire.machine (Wire.input.put g) := by
  rw [Wire.machine_read, Wire.run, kPayload]
  cases Wire.evaluate g with
  | none => rfl
  | some z => rfl

/-- The input to this last compilation step is a computed finite
certificate, without exposing the function-valued field of Cert.Chain. -/
theorem kOutput {g : Γ.I → Wire.Instance} (h : Fast Γ (fun i => kPayload (g i))) :
    Fast Γ (fun i => Wire.machine (Wire.input.put (g i))) :=
  (write_option (kAnswer Γ) (h.optionMap (fun i => kSerialize (g i))
    (fun u x hx _ => kRealize (g := fun i => g (u i)) (x := x) hx))).congr fun _ => k_word _

theorem f_word (g : Facility.Tape.Instance) (h : Facility.Tape.wellFormed g) :
    framed Facility.Tape.answerCodec
      ((Facility.Tape.evaluate g).map (Facility.Tape.serialize g)) =
      Facility.Tape.machine (Facility.Tape.input.put g) := by
  rw [Facility.Tape.machine_put _ h, Facility.Tape.run]
  cases Facility.Tape.evaluate g <;> rfl

theorem fOutput {g : Γ.I → Facility.Tape.Instance} (hw : ∀ i, Facility.Tape.wellFormed (g i))
    (h : Fast Γ (fun i => Facility.Tape.evaluate (g i))) :
    Fast Γ (fun i => Facility.Tape.machine (Facility.Tape.input.put (g i))) :=
  (write_option (fAnswer Γ) (h.optionMap (fun i => Facility.Tape.serialize (g i))
    (fun _ _ hz _ => (vals hz.fst).pair (vals hz.snd)))).congr fun i => f_word _ (hw i)

end KSum.BT.Words
