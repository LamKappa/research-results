import Steiner.BitStrings

/-! # Little-endian natural words

Zero is empty. A leading zero at the most significant end is removed by
the digit constructor whenever its high part is empty. -/
namespace KSum.BT.One

theorem bits_width {n k : ℕ} : n.bits.length ≤ k ↔ n < 2^k := by
  induction n using Nat.binaryRec' generalizing k with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h,List.length_cons]
    cases k with
    | zero =>
      have hn := Nat.bit_ne_zero_iff.mpr h
      simp [hn]
    | succ k =>
      rw [Nat.succ_le_succ_iff,ih,Nat.bit_lt_two_pow_succ_iff]

theorem bits_le (n : ℕ) : n.bits.length ≤ Bits.bitLength n :=
  bits_width.mpr (Bits.lt_pow_bitLength n)

theorem bits_lt (n : ℕ) : n < 2^n.bits.length := bits_width.mp le_rfl

theorem bits_mono {m n : ℕ} (h : m ≤ n) : m.bits.length ≤ n.bits.length :=
  bits_width.mpr (h.trans_lt (bits_lt n))

theorem bits_length_eq {n : ℕ} (hn : n ≠ 0) : n.bits.length = Bits.bitLength n :=
  le_antisymm (bits_le n) ((Nat.log2_lt hn).mpr (bits_lt n))

theorem bits_nil {n : ℕ} : n.bits = [] ↔ n = 0 := by
  constructor
  · intro h
    have hl := bits_lt n
    rw [h,List.length_nil,pow_zero] at hl
    omega
  · rintro rfl
    rfl

theorem bits_head (n : ℕ) : n.bits.headD false = n.bodd := by
  rw [Nat.bodd_eq_bits_head]
  cases n.bits <;> rfl

theorem bits_tail (n : ℕ) : n.bits.tail = n.div2.bits := (Nat.div2_bits_eq_tail n).symm

namespace Digits

def value : W → ℕ
  | [] => 0
  | b :: l => Nat.bit b (value l)

@[simp] theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h,value,ih]

theorem length_value (l : W) : (value l).bits.length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [value,List.length_cons,bits_width,Nat.bit_lt_two_pow_succ_iff]
    exact bits_width.mp ih

def prepend (b : Bool) (xs : W) :=
  if b then true :: xs else if xs.isEmpty then [] else false :: xs

theorem prepend_bits (b : Bool) (n : ℕ) : prepend b n.bits = (Nat.bit b n).bits := by
  cases b with
  | true => exact (Nat.bits_append_bit n true (fun _ => rfl)).symm
  | false =>
    by_cases hn : n = 0
    · subst n
      rfl
    · rw [Nat.bits_append_bit n false (fun h => (hn h).elim)]
      simp [prepend,bits_nil,hn]

theorem value_fold (l : W) :
    l.foldr prepend [] = (value l).bits := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons,value,ih,prepend_bits]

theorem value_reverse (l : W) (b : Bool) :
    value (l.reverse ++ [b]) = l.foldl (fun n d => Nat.bit d n) b.toNat := by
  have go (s t : W) :
      value (s.reverse ++ t) = s.foldl (fun n d => Nat.bit d n) (value t) := by
    induction s generalizing t with
    | nil => rfl
    | cons a s ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih,value,List.foldl_cons]
  rw [go]
  cases b <;> rfl

end Digits
end KSum.BT.One

/-! A single low-to-high traversal performs either addition or subtraction.
The same carry wire records the borrow in subtraction mode. Underflow
is represented by none until the final conversion to a truncated result. -/
namespace KSum.BT.One.Digits

def digit (a b c : Bool) := Bool.xor (Bool.xor a b) c

def transfer (sub a b c : Bool) :=
  let p := if sub then !a else a
  (p && (b || c)) || (b && c)

def target (sub : Bool) (x y : ℕ) (c : Bool) : Option ℕ :=
  if sub then
    if y+c.toNat ≤ x then some (x-y-c.toNat) else none
  else some (x+y+c.toNat)

theorem one_digit (sub : Bool) (x y : ℕ) (c : Bool) :
    target sub x y c =
      (target sub x.div2 y.div2 (transfer sub x.bodd y.bodd c)).map
        (Nat.bit (digit x.bodd y.bodd c)) := by
  have hx := Nat.bodd_add_div2 x
  have hy := Nat.bodd_add_div2 y
  cases sub <;> cases c <;> cases hp : x.bodd <;> cases hq : y.bodd
  all_goals simp only [hp,hq,Bool.toNat_false,Bool.toNat_true] at hx hy
  all_goals simp [target,transfer,digit]
  all_goals first | omega | (split_ifs <;> first | omega | simp)
  all_goals omega

structure Stage where
  x : ℕ
  y : ℕ
  carry : Bool
  acc : W

def Stage.word (s : Stage) :=
  pack s.x.bits (pack s.y.bits (pack [s.carry] s.acc))

def init (x y : ℕ) : Stage := ⟨x,y,false,[]⟩

def tick (sub : Bool) (s : Stage) (_ : Bool) : Stage :=
  ⟨s.x.div2,s.y.div2,transfer sub s.x.bodd s.y.bodd s.carry,
    digit s.x.bodd s.y.bodd s.carry :: s.acc⟩

def tot (sub : Bool) (s : Stage) : Option ℕ :=
  (target sub s.x s.y s.carry).map (fun n => s.acc.foldl (fun u b => Nat.bit b u) n)

theorem tick_total (sub : Bool) (s : Stage) (b : Bool) :
    tot sub (tick sub s b) = tot sub s := by
  unfold tot
  rw [one_digit sub s.x s.y s.carry,Option.map_map]
  rfl

theorem fold_total (sub : Bool) (l : W) (s : Stage) :
    tot sub (l.foldl (tick sub) s) = tot sub s := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons,ih,tick_total]

theorem drained (sub : Bool) (l : W) (s : Stage)
    (hx : s.x.bits.length ≤ l.length) (hy : s.y.bits.length ≤ l.length) :
    (l.foldl (tick sub) s).x = 0 ∧ (l.foldl (tick sub) s).y = 0 := by
  induction l generalizing s with
  | nil =>
    simp only [List.length_nil,Nat.le_zero,List.length_eq_zero_iff,bits_nil] at hx hy
    exact ⟨hx,hy⟩
  | cons b l ih =>
    rw [List.foldl_cons]
    simp only [List.length_cons] at hx hy
    apply ih <;> simp only [tick,Nat.div2_bits_eq_tail,List.length_tail] <;> omega

theorem fold_width (sub : Bool) (l : W) (s : Stage) :
    (l.foldl (tick sub) s).word.length ≤ s.word.length + l.length := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [List.foldl_cons,List.length_cons]
    apply (ih _).trans
    simp only [Stage.word,tick,length_pack,List.length_cons,List.length_nil,
      Nat.div2_bits_eq_tail,List.length_tail]
    omega

def scan (sub : Bool) (x y : ℕ) :=
  (x.bits ++ y.bits).foldl (tick sub) (init x y)

def finish (sub : Bool) (s : Stage) : W :=
  if sub && s.carry then [] else (value (s.acc.reverse ++ [s.carry])).bits

theorem readout (sub : Bool) (s : Stage) (hx : s.x = 0) (hy : s.y = 0) :
    finish sub s = ((tot sub s).getD 0).bits ∧
      (sub && s.carry) = (tot sub s).isNone := by
  obtain ⟨x,y,c,l⟩ := s
  change x = 0 at hx
  change y = 0 at hy
  subst x y
  cases c <;> cases sub <;> simp [finish,tot,target,value_reverse]

theorem scan_spec (sub : Bool) (x y : ℕ) :
    finish sub (scan sub x y) = ((target sub x y false).getD 0).bits ∧
      (sub && (scan sub x y).carry) = (target sub x y false).isNone := by
  obtain ⟨hx,hy⟩ := drained sub (x.bits ++ y.bits) (init x y)
    (by simp [init]) (by simp [init])
  have he : tot sub (scan sub x y) = target sub x y false := by
    rw [scan,fold_total]
    simp [tot,init]
  rw [← he]
  exact readout sub _ hx hy

theorem add_eq (x y : ℕ) : finish false (scan false x y) = (x+y).bits := by
  rw [(scan_spec false x y).1]
  rfl

theorem sub_eq (x y : ℕ) : finish true (scan true x y) = (x-y).bits := by
  rw [(scan_spec true x y).1]
  by_cases h : y ≤ x
  · simp [target,h]
  · simp [target,h,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]

theorem lt_eq (x y : ℕ) : (scan true x y).carry = decide (x < y) := by
  have h := (scan_spec true x y).2
  by_cases hxy : y ≤ x
  · simpa [target,hxy,not_lt_of_ge hxy] using h
  · simpa [target,hxy,lt_of_not_ge hxy] using h

end KSum.BT.One.Digits

/-!
# Compiling the add/subtract circuit

The traversal clock consists of the concatenated inputs. Padding the
shorter operand by zero bits is implemented by the default on an empty
stack. Each next state reads two bits and a carry and pops both inputs.
-/
namespace KSum.BT.One.Works
open Digits

variable {Γ : World} {x y : Γ.I → ℕ} {s : Γ.I → W}
    {a b c : Γ.I → Bool} {z : Γ.I → Stage}

theorem nbodd (h : Works Γ (fun i => (x i).bits)) :
    Works Γ (fun i => [(x i).bodd]) := h.head.congr fun _ => by rw [bits_head]

theorem ndiv2 (h : Works Γ (fun i => (x i).bits)) :
    Works Γ (fun i => (x i).div2.bits) := h.pop.congr fun _ => bits_tail _

theorem nprepend (hb : Works Γ (fun i => [b i])) (hs : Works Γ s) :
    Works Γ (fun i => prepend (b i) (s i)) :=
  hb.cond (hs.push true) (hs.empty.cond (const []) (hs.push false))

theorem nbit (hb : Works Γ (fun i => [b i])) (hx : Works Γ (fun i => (x i).bits)) :
    Works Γ (fun i => (Nat.bit (b i) (x i)).bits) :=
  (hb.nprepend hx).congr fun _ => prepend_bits _ _

theorem nvalue (hs : Works Γ s) : Works Γ (fun i => (value (s i)).bits) := by
  apply (hs.foldr (A := fun _ => W) (fun _ => id) (fun _ => [])
    (fun _ => prepend) (const []) ?_ ?_).congr (fun _ => value_fold _)
  · refine ⟨_,hs.short,?_⟩
    intro i t ht
    change (t.foldr prepend []).length ≤ _
    rw [value_fold]
    exact (length_value t).trans ht.length_le
  · exact fun _ _ _ hb hv _ => hb.nprepend hv

private theorem boolXor (ha : Works Γ (fun i => [a i])) (hb : Works Γ (fun i => [b i])) :
    Works Γ (fun i => [Bool.xor (a i) (b i)]) :=
  (ha.cond hb.bnot hb).congr fun i => by cases a i <;> cases b i <;> rfl

private theorem wire (sub : Bool) (ha : Works Γ (fun i => [a i]))
    (hb : Works Γ (fun i => [b i])) (hc : Works Γ (fun i => [c i])) :
    Works Γ (fun i => [transfer sub (a i) (b i) (c i)]) := by
  have hp : Works Γ (fun i => [if sub then !(a i) else a i]) := by
    cases sub
    · exact ha
    · exact ha.bnot
  exact (hp.band (hb.bor hc)).bor (hb.band hc)

private theorem tick_step (sub : Bool) (hz : Works Γ (fun i => (z i).word)) (b : Γ.I → Bool) :
    Works Γ (fun i => (tick sub (z i) (b i)).word) := by
  unfold Stage.word at hz
  have h₁ := hz.fst
  have h₂ := hz.snd.fst
  have hc := hz.snd.snd.fst
  have hr := hz.snd.snd.snd
  have ht := wire sub h₁.nbodd h₂.nbodd hc
  have hd := (h₁.nbodd.boolXor h₂.nbodd).boolXor hc
  exact h₁.ndiv2.pair (h₂.ndiv2.pair (ht.pair (hd.cons hr)))

private theorem scan_step (sub : Bool) (hx : Works Γ (fun i => (x i).bits))
    (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => (scan sub (x i) (y i)).word) := by
  have hw := hx.append hy
  have h0 : Works Γ (fun i => (init (x i) (y i)).word) :=
    hx.pair (hy.pair ((const [false]).pair (const [])))
  refine hw.foldl (A := fun _ => Stage) (fun _ => Stage.word)
    (fun i => init (x i) (y i)) (fun _ => tick sub) h0 ?_ ?_
  · refine ⟨_,h0.short.add hw.short,?_⟩
    intro i t ht
    exact (fold_width _ _ _).trans (Nat.add_le_add_left ht.length_le _)
  · exact fun _ _ b hz _ _ => tick_step sub hz b

private theorem finish_step (sub : Bool) (hz : Works Γ (fun i => (z i).word)) :
    Works Γ (fun i => finish sub (z i)) := by
  unfold Stage.word at hz
  have hc := hz.snd.snd.fst
  have hr := hz.snd.snd.snd
  exact ((const [sub]).band hc).cond (const []) (hr.rev.append hc).nvalue

theorem nadd (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => (x i + y i).bits) :=
  (finish_step false (scan_step false hx hy)).congr fun _ => add_eq _ _

theorem nsub (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => (x i - y i).bits) :=
  (finish_step true (scan_step true hx hy)).congr fun _ => sub_eq _ _

theorem nlt (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => [decide (x i < y i)]) := by
  have hz := scan_step true hx hy
  unfold Stage.word at hz
  exact hz.snd.snd.fst.congr fun i => by rw [lt_eq]

theorem nle (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => [decide (x i ≤ y i)]) :=
  (hy.nlt hx).bnot.congr fun i => by
    by_cases h : y i < x i
    · simp [h,not_le.mpr h]
    · simp [h,le_of_not_gt h]

end KSum.BT.One.Works

/-! Multiplication is a most-significant-first fold over the first word.
At every prefix the stored product uses at most the sum of the operand
widths. No arithmetical operator is a primitive of the stack program. -/
namespace KSum.BT.One

theorem bits_injective : Function.Injective Nat.bits := by
  intro n m h
  simpa only [Digits.value_bits] using congrArg Digits.value h

theorem bits_mul (a b : ℕ) : (a*b).bits.length ≤ a.bits.length + b.bits.length := by
  apply bits_width.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (bits_lt a) (bits_lt b).le (by positivity)

namespace Digits

def productDigit (y : ℕ) (b : Bool) (a : ℕ) := if b then a+a+y else a+a

theorem product (y : ℕ) (s : W) : s.foldr (productDigit y) 0 = value s * y := by
  induction s with
  | nil => simp [value]
  | cons b s ih =>
    rw [List.foldr_cons,ih,value,Nat.bit_val]
    cases b <;> simp [productDigit] <;> ring

theorem tally (s : W) : s.foldr (fun _ x => x+1) 0 = s.length := by
  induction s with
  | nil => rfl
  | cons b s ih => rw [List.foldr_cons,ih,List.length_cons]

end Digits

namespace Works
open Digits
variable {Γ : World} {x y : Γ.I → ℕ} {s : Γ.I → W}

theorem nmul (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => (x i * y i).bits) := by
  apply (hx.foldr (A := fun _ => ℕ) (fun _ => Nat.bits) (fun _ => 0)
    (fun i => productDigit (y i)) (const []) ?_ ?_).congr
  · intro i
    rw [product,value_bits]
  · refine ⟨_,hx.short.add hy.short,?_⟩
    intro i l hl
    rw [product]
    exact (bits_mul _ _).trans (Nat.add_le_add_right ((length_value l).trans hl.length_le) _)
  · intro Δ u b a hb ha _
    have hd := ha.nadd ha
    apply (hb.cond (hd.nadd (hy.via u)) hd).congr
    intro i
    cases h : b i <;> rfl

theorem wordLength (hs : Works Γ s) : Works Γ (fun i => (s i).length.bits) := by
  apply (hs.foldr (A := fun _ => ℕ) (fun _ => Nat.bits) (fun _ => 0)
    (fun _ _ n => n+1) (const []) ?_ ?_).congr
  · intro i
    rw [tally]
  · refine ⟨_,hs.short.plus 1,?_⟩
    intro i l hl
    rw [tally]
    exact (bits_le _).trans ((BT.bitLength_le _).trans (Nat.succ_le_succ hl.length_le))
  · intro Δ u b n _ hn _
    exact hn.nadd (y := fun _ => 1) (const [true])

theorem nbits (hx : Works Γ (fun i => (x i).bits)) :
    Works Γ (fun i => (Bits.bitLength (x i)).bits) := by
  apply (hx.empty.cond (const [true]) hx.wordLength).congr
  intro i
  by_cases h : x i = 0
  · rw [h]
    rfl
  · simp [bits_nil,h,bits_length_eq h]

theorem nzero (hx : Works Γ (fun i => (x i).bits)) :
    Works Γ (fun i => [decide (x i = 0)]) :=
  hx.nilTest.congr fun _ => by simp only [bits_nil]

theorem nequal (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => [decide (x i = y i)]) :=
  (hx.equal hy).congr fun _ => by simp only [bits_injective.eq_iff]

theorem nmin (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => (min (x i) (y i)).bits) :=
  (Works.ite (hx.nle hy) hx hy).congr fun _ => by rw [min_def]; split <;> rfl

theorem nmax (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => (max (x i) (y i)).bits) :=
  (Works.ite (hx.nle hy) hy hx).congr fun _ => by rw [max_def]; split <;> rfl

end Works
end KSum.BT.One

/-! Long division on the bits of the dividend. Each pass uses a single
shift, comparison and optional subtraction of the unchanged divisor.
The zero divisor convention is quotient zero and remainder the dividend. -/
namespace KSum.BT.One
namespace Digits

def pairBits (p : ℕ × ℕ) := pack p.1.bits p.2.bits

def divDigit (b : ℕ) (d : Bool) (p : ℕ × ℕ) :=
  let v := Nat.bit d p.2
  if b = 0 ∨ v < b then (Nat.bit false p.1,v)
  else (Nat.bit true p.1,v-b)

private theorem unique {b x q r : ℕ} (hb : 0 < b) (he : r + b*q = x) (hr : r < b) :
    (q,r) = (x / b,x % b) := by
  obtain ⟨hq,hm⟩ := (Nat.div_mod_unique hb).mpr ⟨he,hr⟩
  rw [hq,hm]

theorem divDigit_eq (a b : ℕ) (d : Bool) :
    divDigit b d (a/b,a%b) = (Nat.bit d a / b,Nat.bit d a % b) := by
  by_cases hz : b = 0
  · simp [divDigit,hz]
  have hb := Nat.pos_of_ne_zero hz
  have hm := Nat.mod_lt a hb
  have he := Nat.mod_add_div a b
  have hd : d.toNat ≤ 1 := by cases d <;> decide
  simp only [divDigit,hz,false_or,Nat.bit_val,Bool.toNat_false,Bool.toNat_true,add_zero]
  split
  · apply unique hb _ (by assumption)
    rw [← mul_assoc,mul_comm b 2,mul_assoc]
    omega
  · apply unique hb _ (by omega)
    rw [Nat.mul_add,mul_one,← mul_assoc,mul_comm b 2,mul_assoc]
    omega

theorem div_fold (b : ℕ) (s : W) :
    s.foldr (divDigit b) (0,0) = (value s / b,value s % b) := by
  induction s with
  | nil => simp [value]
  | cons d s ih => rw [List.foldr_cons,ih,divDigit_eq,value]

theorem div_space (b : ℕ) (s : W) :
    (pairBits (s.foldr (divDigit b) (0,0))).length ≤ 3*s.length + 1 := by
  have hq := (bits_mono (Nat.div_le_self (value s) b)).trans (length_value s)
  have hr := (bits_mono (Nat.mod_le (value s) b)).trans (length_value s)
  simp only [div_fold,pairBits,length_pack]
  omega

end Digits

namespace Works
open Digits
variable {Γ : World} {x y : Γ.I → ℕ} {d : Γ.I → Bool} {p : Γ.I → ℕ × ℕ}

private theorem div_step (hy : Works Γ (fun i => (y i).bits))
    (hd : Works Γ (fun i => [d i])) (hp : Works Γ (fun i => pairBits (p i))) :
    Works Γ (fun i => pairBits (divDigit (y i) (d i) (p i))) := by
  unfold pairBits at hp
  have hv := hd.nbit hp.snd
  have hlt := hy.nzero.bor (hv.nlt hy)
  have keep := ((const [false]).nbit hp.fst).pair hv
  have take := ((const [true]).nbit hp.fst).pair (hv.nsub hy)
  apply (hlt.cond keep take).congr
  intro i
  simp only [Bool.or_eq_true,decide_eq_true_eq,divDigit]
  split <;> rfl

theorem ndivmod (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => pack (x i / y i).bits (x i % y i).bits) := by
  apply (hx.foldr (A := fun _ => ℕ × ℕ) (fun _ => pairBits) (fun _ => (0,0))
    (fun i => divDigit (y i)) (const (pairBits (0,0))) ?_ ?_).congr
  · intro i
    rw [div_fold,value_bits]
    rfl
  · refine ⟨_,(hx.short.scale 3).plus 1,?_⟩
    intro i s hs
    exact (div_space _ s).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs.length_le) _)
  · exact fun u _ _ hd hp _ => div_step (hy.via u) hd hp

theorem ndiv (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => (x i / y i).bits) := (hx.ndivmod hy).fst

theorem nmod (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => (x i % y i).bits) := (hx.ndivmod hy).snd

end Works
end KSum.BT.One

/-!
# Euclid with a word-length clock

One step uses at most two remainder computations. Whenever the first
component remains positive, it has strictly less than half its former
value. Traversing the original first operand therefore suffices.
-/
namespace KSum.BT.One
namespace Digits

def euclid (s : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  if s.1 = 0 then s else
  let r := s.2 % s.1
  if r = 0 then (0,s.1) else (s.1 % r,r)

theorem euclid_gcd (s : ℕ × ℕ) (d : Bool) :
    (euclid s d).1.gcd (euclid s d).2 = s.1.gcd s.2 := by
  obtain ⟨a,b⟩ := s
  by_cases ha : a = 0
  · simp [euclid,ha]
  rw [show (a,b).1.gcd (a,b).2 = (b%a).gcd a from Nat.gcd_rec a b]
  by_cases hr : b%a = 0
  · simp [euclid,ha,hr]
  simp only [euclid,ite_eq_right ha,ite_eq_right hr]
  exact (Nat.gcd_rec (b%a) a).symm

theorem euclid_shrink (s : ℕ × ℕ) (d : Bool) {k : ℕ}
    (ha : s.1 < 2^(k+1)) : (euclid s d).1 < 2^k := by
  obtain ⟨a,b⟩ := s
  change a < 2^(k+1) at ha
  by_cases hz : a = 0
  · simp [euclid,hz]
  by_cases hr : b%a = 0
  · simp [euclid,hr,hz]
  have h := WordOps.Binary.half_remainder (Nat.pos_of_ne_zero hr)
    (Nat.mod_lt b (Nat.pos_of_ne_zero hz))
  rw [pow_succ] at ha
  simp only [euclid,ite_eq_right hz,ite_eq_right hr]
  omega

theorem euclid_fold (l : W) (s : ℕ × ℕ) (ha : s.1 < 2^l.length) :
    (l.foldl euclid s).2 = Nat.gcd s.1 s.2 := by
  induction l generalizing s with
  | nil =>
    have hz : s.1 = 0 := by simpa using ha
    simp [hz]
  | cons d l ih =>
    rw [List.foldl_cons,ih _ (euclid_shrink _ _ ha),euclid_gcd]

theorem euclid_size (s : ℕ × ℕ) (d : Bool) :
    max (euclid s d).1 (euclid s d).2 ≤ max s.1 s.2 := by
  have h₁ := Nat.mod_le s.2 s.1
  have h₂ := Nat.mod_le s.1 (s.2%s.1)
  simp only [euclid]
  split
  · exact le_rfl
  · split <;> dsimp only <;> omega

theorem euclid_space (s : ℕ × ℕ) (l : W) :
    (pairBits (l.foldl euclid s)).length ≤
      3 * (s.1.bits.length + s.2.bits.length) + 1 := by
  have bound : max (l.foldl euclid s).1 (l.foldl euclid s).2 ≤ max s.1 s.2 := by
    induction l generalizing s with
    | nil => exact le_rfl
    | cons d l ih => exact (ih _).trans (euclid_size s d)
  have h₁ := bits_mono ((le_max_left ..).trans bound)
  have h₂ := bits_mono ((le_max_right ..).trans bound)
  have hm : (max s.1 s.2).bits.length ≤ s.1.bits.length + s.2.bits.length := by
    rw [max_def]
    split <;> omega
  rw [pairBits,length_pack]
  omega

end Digits

namespace Works
open Digits

variable {Γ : World} {x y : Γ.I → ℕ} {s : Γ.I → ℕ × ℕ}

private theorem euclid_step (hs : Works Γ (fun i => pairBits (s i))) (d : Γ.I → Bool) :
    Works Γ (fun i => pairBits (euclid (s i) (d i))) := by
  unfold pairBits at hs
  have hr := hs.snd.nmod hs.fst
  have hz : Works Γ (fun _ => Nat.bits 0) := const []
  have stop := hz.pair hs.fst
  have next := (hs.fst.nmod hr).pair hr
  apply (Works.ite hs.fst.nzero hs (Works.ite hr.nzero stop next)).congr
  intro i
  simp only [euclid]
  split
  · rfl
  · split <;> rfl

theorem ngcd (hx : Works Γ (fun i => (x i).bits)) (hy : Works Γ (fun i => (y i).bits)) :
    Works Γ (fun i => (Nat.gcd (x i) (y i)).bits) := by
  have go : Works Γ (fun i => pairBits ((x i).bits.foldl euclid (x i,y i))) := by
    refine hx.foldl (A := fun _ => ℕ × ℕ) (fun _ => pairBits) (fun i => (x i,y i))
      (fun _ => euclid) (hx.pair hy) ?_ ?_
    · exact ⟨_, ((hx.short.add hy.short).scale 3).plus 1, fun _ _ _ => euclid_space _ _⟩
    · exact fun _ _ b hs _ _ => euclid_step hs b
  unfold pairBits at go
  apply go.snd.congr
  intro i
  exact congrArg Nat.bits (euclid_fold (x i).bits (x i,y i) (bits_lt _))

end Works
end KSum.BT.One

namespace KSum.BT.One
open WordOps

/-- A sign and a canonical little-endian magnitude. -/
structure Signed (Γ : World) (a : Γ.I → ℤ) : Prop where
  negative : Works Γ (fun i => [decide (a i < 0)])
  mag : Works Γ (fun i => (a i).natAbs.bits)

namespace Signed
variable {Γ : World} {a b : Γ.I → ℤ} {x y : Γ.I → ℕ}

theorem congr (h : Signed Γ a) (e : ∀ i, a i = b i) : Signed Γ b := funext e ▸ h

theorem int (h : Works Γ (fun i => (x i).bits)) :
    Signed Γ (fun i => (x i : ℤ)) :=
  ⟨(Works.const [false]).congr fun _ => by simp,h.congr fun _ => by rw [Int.natAbs_natCast]⟩

theorem diff (h : Works Γ (fun i => (x i).bits)) (k : Works Γ (fun i => (y i).bits)) :
    Signed Γ (fun i => (x i : ℤ) - y i) :=
  ⟨(h.nlt k).congr (fun i => by simp only [List.cons.injEq,decide_eq_decide,and_true]; omega),
    ((h.nsub k).nadd (k.nsub h)).congr fun i => congrArg Nat.bits (by omega)⟩

def positive (a : ℤ) := if a < 0 then 0 else a.natAbs
def minus (a : ℤ) := if a < 0 then a.natAbs else 0

theorem decompose (z : ℤ) : (positive z : ℤ) - minus z = z := by
  unfold positive minus
  split <;> omega

theorem pos (h : Signed Γ a) :
    Works Γ (fun i => (positive (a i)).bits) :=
  (Works.ite h.negative (Works.const (Nat.bits 0)) h.mag).congr
    fun _ => by unfold positive; split <;> rfl

theorem neg (h : Signed Γ a) :
    Works Γ (fun i => (minus (a i)).bits) :=
  (Works.ite h.negative h.mag (Works.const (Nat.bits 0))).congr
    fun _ => by unfold minus; split <;> rfl

theorem add (h : Signed Γ a) (k : Signed Γ b) : Signed Γ (fun i => a i + b i) := by
  apply (diff (h.pos.nadd k.pos) (h.neg.nadd k.neg)).congr
  intro i
  have := decompose (a i)
  have := decompose (b i)
  omega

theorem sub (h : Signed Γ a) (k : Signed Γ b) : Signed Γ (fun i => a i - b i) := by
  apply (diff (h.pos.nadd k.neg) (h.neg.nadd k.pos)).congr
  intro i
  have := decompose (a i)
  have := decompose (b i)
  omega

theorem mul (h : Signed Γ a) (k : Signed Γ b) : Signed Γ (fun i => a i * b i) := by
  apply (diff ((h.pos.nmul k.pos).nadd (h.neg.nmul k.neg))
    ((h.neg.nmul k.pos).nadd (h.pos.nmul k.neg))).congr
  intro i
  push_cast
  conv => rhs; rw [← decompose (a i),← decompose (b i)]
  ring

theorem lt (h : Signed Γ a) (k : Signed Γ b) : Works Γ (fun i => [decide (a i < b i)]) :=
  (h.sub k).negative.congr fun i => by simp only [sub_neg]

theorem le (h : Signed Γ a) (k : Signed Γ b) : Works Γ (fun i => [decide (a i ≤ b i)]) :=
  (k.lt h).bnot.congr fun i => by
    by_cases e : a i ≤ b i
    · simp [e,not_lt.mpr e]
    · simp [e,lt_of_not_ge e]

theorem equal (h : Signed Γ a) (k : Signed Γ b) : Works Γ (fun i => [decide (a i = b i)]) :=
  ((h.le k).band (k.le h)).congr fun i => congrArg List.singleton
    (Bool.eq_iff_iff.mpr (by
      rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
      exact le_antisymm_iff.symm))

theorem zeroTest (h : Signed Γ a) : Works Γ (fun i => [decide (a i = 0)]) :=
  h.mag.nzero.congr fun i => by simp

theorem sign (h : Signed Γ a) : Signed Γ (fun i => (a i).sign) := by
  refine ⟨h.negative.congr ?_,
    (Works.ite h.zeroTest (Works.const (Nat.bits 0)) (Works.const (Nat.bits 1))).congr ?_⟩
  · intro i
    rcases lt_trichotomy (a i) 0 with e|e|e
    · rw [Int.sign_eq_neg_one_of_neg e,decide_eq_true e]; rfl
    · rw [e]; rfl
    · rw [Int.sign_eq_one_of_pos e,decide_eq_false e.not_gt]; rfl
  · intro i
    rcases lt_trichotomy (a i) 0 with e|e|e
    · rw [Int.sign_eq_neg_one_of_neg e,ite_eq_right e.ne]; rfl
    · rw [e]; rfl
    · rw [Int.sign_eq_one_of_pos e,ite_eq_right e.ne']; rfl

end Signed
end KSum.BT.One

namespace KSum.BT.One
open Wire

namespace Framing

theorem fixed_bits (n : ℕ) : fixed n.bits.length n = n.bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h,List.length_cons,fixed,Nat.bit_div_two,Nat.bit_mod_two,ih]
    cases b <;> rfl

def payload (n : ℕ) := if n = 0 then [false] else n.bits
@[simp] theorem plen (n : ℕ) : (payload n).length = Bits.bitLength n := by
  unfold payload
  split
  next h => subst n; rfl
  next h => exact bits_length_eq h

theorem nat_form (n : ℕ) :
    natCodec.put n = unary (payload n).length ++ payload n := by
  change unary (Bits.bitLength n) ++ fixed (Bits.bitLength n) n = _
  rw [plen]
  by_cases h : n=0
  · subst n; rfl
  · rw [← bits_length_eq h,fixed_bits,payload,ite_eq_right h]

theorem unary_s (n : ℕ) : unary (n+1) = true :: unary n := by
  simp only [unary,List.replicate_succ,List.cons_append]

theorem drop_first (n : ℕ) (s : W) (h : n ≠ 0) :
    (unary n ++ s).tail = unary (n-1) ++ s := by
  cases n with
  | zero => contradiction
  | succ n => rw [unary_s]; rfl

theorem unary_flag (n : ℕ) (s : W) :
    (unary n ++ s).headD false = decide (0 < n) := by
  cases n with
  | zero => rfl
  | succ n => rw [unary_s]; rfl

end Framing

namespace Works
open Framing
variable {Γ : World} {x y : Γ.I → W} {n : Γ.I → ℕ}

theorem unaryLength (h : Works Γ x) : Works Γ (fun i => unary (x i).length) := by
  let f := fun (_ : Bool) (a : W) => true :: a
  have e (s : W) : s.foldr f [false] = unary s.length := by
    induction s with
    | nil => rfl
    | cons a s ih => rw [List.foldr_cons,ih,List.length_cons,unary_s]
  refine (h.foldr (fun _ => id) (fun _ => [false]) (fun _ => f)
    (const [false]) ?_ (fun _ _ _ _ hz _ => hz.push true)).congr fun i => e (x i)
  refine ⟨_,h.short.plus 1,fun i s hs => ?_⟩
  simp only [id,e,unary,List.length_append,List.length_replicate,List.length_singleton]
  exact Nat.add_le_add_right hs.length_le _

theorem writeNat (h : Works Γ (fun i => (n i).bits)) :
    Works Γ (fun i => natCodec.put (n i)) := by
  have p : Works Γ (fun i => payload (n i)) := by
    apply (h.empty.cond (const [false]) h).congr
    intro i
    simp [payload,bits_nil]
  exact (p.unaryLength.append p).congr fun _ => (nat_form _).symm

theorem unaryRead (h : Works Γ (fun i => unary (n i) ++ x i)) :
    Works Γ (fun i => pack (List.replicate (n i) true) (x i)) := by
  have sn : Fits Γ n := h.short.mono fun i => by
    simp only [unary,List.length_append,List.length_replicate]; omega
  let s := fun i j => pack (List.replicate j true) (unary (n i-j) ++ x i)
  have space : Register Γ n s := by
    refine ⟨_,((sn.scale 2).plus 1).add h.short,fun i j hj => ?_⟩
    simp only [s,length_pack,List.length_replicate,unary,List.length_append]
    omega
  have st : Works Γ (fun i => s i (n i)) := by
    refine loopBy sn s ((const []).pair h) space ?_ ?_
    · intro Δ u j _ hw
      exact hw.snd.head.congr fun i => by simp only [unary_flag,List.cons.injEq,decide_eq_decide,and_true]; omega
    · intro Δ u j hj hw
      apply ((hw.fst.push true).pair hw.snd.pop).congr
      intro i
      dsimp only [s]
      rw [List.replicate_succ,drop_first _ _ (Nat.sub_ne_zero_of_lt (hj i)), Nat.sub_sub]
  exact (st.fst.pair st.snd.pop).congr fun _ => by rw [Nat.sub_self]; rfl

theorem splitFields (h : Works Γ (fun i => unary (x i).length ++ x i ++ y i)) :
    Works Γ (fun i => pack (x i) (y i)) := by
  have u := unaryRead (x := fun i => x i ++ y i) (n := fun i => (x i).length)
    (h.congr fun _ => List.append_assoc ..)
  have len : Short Γ x := u.fst.short.mono fun _ => List.length_replicate.ge
  let r := fun i j => pack (List.replicate ((x i).length-j) true)
    (pack (((x i).take j).reverse) ((x i).drop j ++ y i))
  have space : Register Γ (fun i => (x i).length) r := by
    refine ⟨_,((len.scale 4).plus 2).add u.snd.short,fun i j _ => ?_⟩
    simp only [r,length_pack,List.length_replicate,List.length_reverse,List.length_take,
      List.length_append,List.length_drop]; omega
  have done : Works Γ (fun i => r i (x i).length) := by
    refine loopBy len r (u.fst.pair ((const []).pair u.snd)) space ?_ ?_
    · intro Δ v j _ hw
      refine hw.fst.nonempty.congr fun i => ?_
      by_cases h : j i < (x (v i)).length
      · have e := Nat.sub_pos_of_lt h
        obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
        simp [he,h]
      · simp [Nat.sub_eq_zero_of_le (by omega : (x (v i)).length ≤ j i),h]
    · intro Δ v j hj hw
      have a := hw.snd.snd
      apply (hw.fst.pop.pair ((a.head.cons hw.snd.fst).pair a.pop)).congr
      intro i
      dsimp only [r]
      rw [List.drop_eq_getElem_cons (hj i),List.take_succ_eq_append_getElem (hj i),
        List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons_append,
        List.headD_cons,List.tail_cons,List.tail_replicate,Nat.sub_sub]
  exact (done.snd.fst.rev.pair done.snd.snd).congr fun _ => by simp

theorem readNatField (h : Works Γ (fun i => natCodec.put (n i) ++ y i)) :
    Works Γ (fun i => pack (n i).bits (y i)) := by
  have p := splitFields (x := fun i => payload (n i)) (y := y)
    (h.congr fun _ => by rw [nat_form])
  have v := (p.fst.equal (const [false])).cond (const []) p.fst
  refine (v.pair p.snd).congr fun i => ?_
  by_cases hn : n i = 0
  · rw [hn]; rfl
  · have hn' : (n i).bits ≠ [false] := by
      intro e
      have r := Digits.value_bits (n i)
      rw [e] at r
      exact hn r.symm
    simp [payload,hn,hn']

theorem readNat (h : Works Γ (fun i => natCodec.put (n i))) :
    Works Γ (fun i => (n i).bits) :=
  (readNatField (n := n) (y := fun _ => [])
    (h.congr fun _ => (List.append_nil _).symm)).fst

end Works
end KSum.BT.One

namespace KSum.BT.One

structure Fraction (Γ : World) (x : Γ.I → ℚ) : Prop where
  num : Signed Γ (fun i => (x i).num)
  den : Works Γ (fun i => (x i).den.bits)

namespace Fraction
variable {Γ : World} {x y : Γ.I → ℚ}

theorem congr (h : Fraction Γ x) (e : ∀ i, x i = y i) : Fraction Γ y := funext e ▸ h

/-- The only reduction operation used for rational arithmetic.
In particular the denominator is reset to one in the zero-divisor case. -/
theorem reduce {a d : Γ.I → ℤ} (ha : Signed Γ a) (hd : Signed Γ d) :
    Fraction Γ (fun i => Rat.divInt (a i) (d i)) := by
  have hg := hd.mag.ngcd ha.mag
  have p := ha.mag.ndiv hg
  have r := hd.mag.ndiv hg
  refine ⟨(hd.sign.mul (ha.sign.mul (Signed.int p))).congr ?_,
    (Works.ite hd.zeroTest (Works.const (Nat.bits 1)) r).congr ?_⟩
  · intro i
    have dv : (↑((d i).gcd (a i)) : ℤ) ∣ ((a i).natAbs : ℤ) := by
      rw [Int.gcd_eq_natAbs]
      exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    rw [Rat.num_divInt,← Int.gcd_eq_natAbs,Int.natCast_ediv,
      ← Int.mul_ediv_assoc (a i).sign dv,Int.sign_mul_natAbs,
      ← Int.mul_ediv_assoc (d i).sign (Int.gcd_dvd_right _ _)]
  · intro i
    rw [Rat.den_divInt,Int.gcd_eq_natAbs]
    split <;> rfl

theorem ofNat {n : Γ.I → ℕ} (h : Works Γ (fun i => (n i).bits)) :
    Fraction Γ (fun i => (n i : ℚ)) := by
  refine ⟨(Signed.int h).congr ?_, (Works.const (Nat.bits 1)).congr ?_⟩
  · intro i; simp
  · intro i; simp

theorem cross (h : Fraction Γ x) (k : Fraction Γ y) :
    Signed Γ (fun i => (x i).num * ((y i).den : ℤ)) :=
  h.num.mul (Signed.int k.den)

theorem add (h : Fraction Γ x) (k : Fraction Γ y) : Fraction Γ (fun i => x i + y i) :=
  (reduce ((h.cross k).add (k.cross h)) (Signed.int (h.den.nmul k.den))).congr
    fun i => by rw [Rat.divInt_ofNat,Rat.add_def,Rat.normalize_eq_mkRat]

theorem sub (h : Fraction Γ x) (k : Fraction Γ y) : Fraction Γ (fun i => x i - y i) :=
  (reduce ((h.cross k).sub (k.cross h)) (Signed.int (h.den.nmul k.den))).congr
    fun i => by rw [Rat.divInt_ofNat,Rat.sub_def,Rat.normalize_eq_mkRat]

theorem mul (h : Fraction Γ x) (k : Fraction Γ y) : Fraction Γ (fun i => x i * y i) :=
  (reduce (h.num.mul k.num) (Signed.int (h.den.nmul k.den))).congr
    fun i => by rw [Rat.divInt_ofNat,Rat.mul_def,Rat.normalize_eq_mkRat]

theorem div (h : Fraction Γ x) (k : Fraction Γ y) : Fraction Γ (fun i => x i / y i) := by
  apply (reduce (h.cross k) (k.cross h)).congr
  intro i
  rw [Rat.divInt_eq_div,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    ← Rat.mul_den_eq_num,← Rat.mul_den_eq_num,mul_assoc,mul_assoc,mul_comm ((y i).den : ℚ)]
  exact mul_div_mul_right _ _ (mul_ne_zero (Nat.cast_ne_zero.mpr (x i).den_ne_zero)
    (Nat.cast_ne_zero.mpr (y i).den_ne_zero))

theorem le (h : Fraction Γ x) (k : Fraction Γ y) :
    Works Γ (fun i => [decide (x i ≤ y i)]) := by
  refine ((h.cross k).le (k.cross h)).congr fun i => ?_
  have a : (0:ℚ) < (x i).den := Nat.cast_pos.mpr (x i).den_pos
  have b : (0:ℚ) < (y i).den := Nat.cast_pos.mpr (y i).den_pos
  simp only [List.cons.injEq,decide_eq_decide,and_true]
  rw [← Int.cast_le (R := ℚ),Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    ← div_le_div_iff₀ a b,Rat.num_div_den,Rat.num_div_den]

theorem lt (h : Fraction Γ x) (k : Fraction Γ y) :
    Works Γ (fun i => [decide (x i < y i)]) := by
  refine ((h.cross k).lt (k.cross h)).congr fun i => ?_
  have a : (0:ℚ) < (x i).den := Nat.cast_pos.mpr (x i).den_pos
  have b : (0:ℚ) < (y i).den := Nat.cast_pos.mpr (y i).den_pos
  simp only [List.cons.injEq,decide_eq_decide,and_true]
  rw [← Int.cast_lt (R := ℚ),Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    ← div_lt_div_iff₀ a b,Rat.num_div_den,Rat.num_div_den]

theorem eqTest (h : Fraction Γ x) (k : Fraction Γ y) :
    Works Γ (fun i => [decide (x i = y i)]) := by
  refine ((h.cross k).equal (k.cross h)).congr fun i => ?_
  simp only [List.cons.injEq,decide_eq_decide,and_true]
  exact Rat.eq_iff_mul_eq_mul.symm

theorem write (h : Fraction Γ x) :
    Works Γ (fun i => (D.rat (x i)).tape) :=
  ((h.num.negative.cons (h.num.mag.writeNat.append h.den.writeNat)).push true).push true

theorem read (h : Works Γ (fun i => (D.rat (x i)).tape)) : Fraction Γ x := by
  have f := Works.readNatField (n := fun i => (x i).num.natAbs)
    (y := fun i => Wire.natCodec.put (x i).den) h.pop.pop.pop
  exact ⟨⟨h.pop.pop.head,f.fst⟩,f.snd.readNat⟩

end Fraction
end KSum.BT.One
