import Steiner.Scalars

/- A first-order language with binary words and explicit environments.
Programs cannot contain a host function. Input, output, continuations
and loop registers are data, with their lengths charged at every call. -/
namespace KSum.BT
open WordOps

inductive D
  | nil
  | pair (a b : D)
  | nat (n : ℕ)
  | rat (q : ℚ)
deriving DecidableEq, Repr

namespace D

def width : D → ℕ
  | .nil => 2
  | .pair a b => 2 + a.width + b.width
  | .nat n => 3 + 2 * Bits.bitLength n
  | .rat q => 3 + 2 * ratSize q

@[simp] theorem width_nil : width nil = 2 := rfl
@[simp] theorem width_pair (a b) : width (pair a b) = 2 + width a + width b := rfl
@[simp] theorem width_nat (n) : width (nat n) = 3 + 2 * Bits.bitLength n := rfl
@[simp] theorem width_rat (q) : width (rat q) = 3 + 2 * ratSize q := rfl

def tape : D → List Bool
  | .nil => [false,false]
  | .pair a b => false :: true :: (a.tape ++ b.tape)
  | .nat n => true :: false :: Wire.natCodec.put n
  | .rat q => true :: true :: decide (q.num < 0) ::
      (Wire.natCodec.put q.num.natAbs ++ Wire.natCodec.put q.den)

@[simp] theorem tape_length (x : D) : x.tape.length = x.width := by
  induction x with
  | nil => rfl
  | pair a b ha hb => simp only [tape,List.length_cons,List.length_append,ha,hb,width]; omega
  | nat n => simp only [tape,List.length_cons,Wire.nat_length,width]; omega
  | rat q => simp only [tape,List.length_cons,List.length_append,Wire.nat_length,width,ratSize]; omega

def flag (b : Bool) := if b then pair nil nil else nil
def test : D → Bool
  | .nil => false
  | _ => true

@[simp] theorem flag_test (b) : test (flag b) = b := by cases b <;> rfl
@[simp] theorem width_flag (b) : (flag b).width ≤ 6 := by cases b <;> decide

def head : D → D
  | .pair a _ => a
  | _ => .nil

def tail : D → D
  | .pair _ a => a
  | _ => .nil

def num : D → ℕ
  | .nat n => n
  | _ => 0

def frac : D → ℚ
  | .rat q => q
  | _ => 0

end D

inductive Op
  | fst | snd | test | same | lex
  | natural (op : NatOp)
  | rational (op : RatOp)
  | testN (op : NatCmp)
  | testQ (op : RatCmp)
  | cast | numerator | denominator | negative | bits
deriving DecidableEq, Repr

def Op.run (op : Op) (x : D) : D × ℕ :=
  match op with
  | .fst => (x.head,1)
  | .snd => (x.tail,1)
  | .test => (.flag x.test,1)
  | .same => (.flag (decide (x.head.tape = x.tail.tape)),x.width)
  | .lex => (.flag (decide (x.head.tape ≤ x.tail.tape)),x.width)
  | .natural t => let a := runNat t x.head.num x.tail.num; (.nat a.1, a.2)
  | .rational t => let a := runRat t x.head.frac x.tail.frac; (.rat a.1, a.2)
  | .testN t => let a := cmpNat t x.head.num x.tail.num; (.flag a.1, a.2)
  | .testQ t => let a := cmpRat t x.head.frac x.tail.frac; (.flag a.1, a.2)
  | .cast => let a := ofNat x.num; (.rat a.1,a.2)
  | .numerator => let a := WordOps.numerator x.frac; (.nat a.1,a.2)
  | .denominator => let a := WordOps.denominator x.frac; (.nat a.1,a.2)
  | .negative => let a := WordOps.negative x.frac; (.flag a.1,a.2)
  | .bits => let a := WordOps.readNat x.num; (.nat a.1,a.2)

inductive Code
  | copy
  | lit (v : D)
  | atom (t : Op)
  | seq (a b : Code)
  | both (a b : Code)
  | fork (cond yes no : Code)
  | fold (body : Code)
  | iter (body : Code)
  | descend (leaf join : Code)
deriving Repr

namespace Code

abbrev Result := D × ℕ
def pass (x z : D) (n : ℕ) : Result := (z, n + (1 + x.width + z.width))

/-- A fold over a proper cons list. A step sees the explicitly saved
environment, the element and the accumulator computed for the suffix. -/
def spine (f : D → Result) (env init : D) : D → Result
  | .pair x xs =>
    let tail := spine f env init xs
    let val := f (.pair env (.pair x tail.1))
    pass (.pair env (.pair init (.pair x xs))) val.1 (tail.2 + val.2)
  | v => pass (.pair env (.pair init v)) init 0

/-- At call i the old accumulator is paired with the binary index i. -/
def times (f : D → Result) (env init : D) : ℕ → Result
  | 0 => pass (.pair env (.pair init (.nat 0))) init 0
  | i+1 =>
    let prev := times f env init i
    let val := f (.pair env (.pair (.nat i) prev.1))
    pass (.pair env (.pair init (.nat (i+1)))) val.1 (prev.2 + val.2)

/-- Postorder reduction. A leaf is (label,nil), a fork (label,(l,r)).
Both children receive the same environment. -/
def post (leaf fork : D → Result) (env : D) : D → Result
  | .pair v (.pair a b) =>
    let l := post leaf fork env a
    let r := post leaf fork env b
    let val := fork (.pair env (.pair v (.pair l.1 r.1)))
    pass (.pair env (.pair v (.pair a b))) val.1 (l.2 + r.2 + val.2)
  | a =>
    let val := leaf (.pair env a.head)
    pass (.pair env a) val.1 val.2

def run : Code → D → Result
  | .copy, x => pass x x 0
  | .lit y, x => pass x y 0
  | .atom op, x => let y := op.run x; pass x y.1 y.2
  | .seq p q, x =>
    let y := run p x
    let z := run q y.1
    pass x z.1 (y.2 + z.2)
  | .both p q, x =>
    let a := run p x
    let b := run q x
    pass x (.pair a.1 b.1) (a.2 + b.2)
  | .fork cond yes no, x =>
    let a := run cond x
    let b := if a.1.test then run yes x else run no x
    pass x b.1 (a.2 + b.2)
  | .fold body, x =>
    let y := spine (run body) x.head x.tail.head x.tail.tail
    pass x y.1 y.2
  | .iter body, x =>
    let y := times (run body) x.head x.tail.head x.tail.tail.num
    pass x y.1 y.2
  | .descend a b, x =>
    let y := post (run a) (run b) x.head x.tail
    pass x y.1 y.2

theorem overhead (p : Code) (x : D) :
    1 + x.width + (run p x).1.width ≤ (run p x).2 := by
  cases p <;> rw [run] <;> exact Nat.le_add_left _ _


end Code
end KSum.BT

/-! # Self-delimiting data and size bounds for individual instructions -/
namespace KSum.BT
open Bits WordOps

namespace D

private theorem nat_prefix {a b : ℕ} {s t : List Bool}
    (h : Wire.natCodec.put a ++ s = Wire.natCodec.put b ++ t) : a = b ∧ s = t := by
  have he := congrArg Wire.natCodec.get h
  rwa [Wire.natCodec.roundtrip, Wire.natCodec.roundtrip, Option.some.injEq, Prod.mk.injEq] at he

/-- A valid data word can be followed by an arbitrary suffix. -/
theorem tape_prefix {x y : D} {s t : List Bool} (h : x.tape ++ s = y.tape ++ t) :
    x = y ∧ s = t := by
  induction x generalizing y s t with
  | nil => cases y <;> simp [tape] at h ⊢; exact h
  | pair a b ha hb =>
    cases y with
    | pair u v =>
      simp only [tape,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at h
      obtain ⟨rfl,hv⟩ := ha h
      obtain ⟨rfl,rfl⟩ := hb hv
      exact ⟨rfl,rfl⟩
    | _ => simp [tape] at h
  | nat a =>
    cases y with
    | nat b =>
      simp only [tape,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨rfl,rfl⟩ := nat_prefix h
      exact ⟨rfl,rfl⟩
    | _ => simp [tape] at h
  | rat a =>
    cases y with
    | rat b =>
      simp only [tape,List.cons_append,List.cons.injEq,true_and,List.append_assoc,
        decide_eq_decide] at h
      obtain ⟨hn,hd⟩ := nat_prefix h.2
      obtain ⟨he,hs⟩ := nat_prefix hd
      have hsign := h.1
      exact ⟨congrArg rat (Rat.ext (by omega) he),hs⟩
    | _ => simp [tape] at h

theorem tape_injective : Function.Injective tape := by
  intro x y h
  exact (tape_prefix (s := []) (t := []) (by simpa using h)).1

theorem two_le_width (x : D) : 2 ≤ x.width := by
  cases x <;> simp only [width] <;> omega

theorem head_le (x : D) : x.head.width ≤ x.width := by
  cases x <;> simp only [width,head] <;> omega

theorem tail_le (x : D) : x.tail.width ≤ x.width := by
  cases x <;> simp only [width,tail] <;> omega

theorem num_le (x : D) : bitLength x.num ≤ x.width := by
  cases x <;> simp only [num,width,show bitLength 0 = 1 from rfl] <;> omega

theorem frac_le (x : D) : ratSize x.frac ≤ x.width + 1 := by
  cases x <;> simp only [frac,width,show ratSize 0 = 3 from rfl] <;> omega

end D

namespace Op

private theorem head_num (x : D) : bitLength x.head.num ≤ x.width :=
  x.head.num_le.trans x.head_le

private theorem tail_num (x : D) : bitLength x.tail.num ≤ x.width :=
  x.tail.num_le.trans x.tail_le

private theorem head_frac (x : D) : ratSize x.head.frac ≤ x.width + 1 :=
  x.head.frac_le.trans (Nat.succ_le_succ x.head_le)

private theorem tail_frac (x : D) : ratSize x.tail.frac ≤ x.width + 1 :=
  x.tail.frac_le.trans (Nat.succ_le_succ x.tail_le)

theorem output_width (op : Op) (x : D) : (op.run x).1.width ≤ 20 * (x.width + 2) := by
  have ha := head_num x
  have hb := tail_num x
  have h₁ := head_frac x
  have h₂ := tail_frac x
  have hn := x.num_le
  have hq := x.frac_le
  cases op with
  | fst => exact x.head_le.trans (by omega)
  | snd => exact x.tail_le.trans (by omega)
  | natural op =>
    have := runNat_size op x.head.num x.tail.num
    simp only [run,D.width_nat]
    omega
  | rational op =>
    have := runRat_size op x.head.frac x.tail.frac
    simp only [run,D.width_rat]
    omega
  | cast =>
    simp only [run,D.width_rat,ofNat_size]
    omega
  | numerator =>
    have := numerator_size x.frac
    simp only [run,D.width_nat]
    omega
  | denominator =>
    have := denominator_size x.frac
    simp only [run,D.width_nat]
    omega
  | bits =>
    simp only [run,D.width_nat,readNat_fst]
    have hh : bitLength (bitLength x.num) ≤ bitLength x.num + 1 :=
      Nat.succ_le_succ (Nat.log2_le_self _)
    omega
  | test | same | lex | testN _ | testQ _ | negative =>
    simp only [run]
    exact (D.width_flag _).trans (by omega)

theorem run_cost (op : Op) (x : D) : (op.run x).2 ≤ (2 * (x.width+2))^12 := by
  have ha := head_num x
  have hb := tail_num x
  have h₁ := head_frac x
  have h₂ := tail_frac x
  have hn := x.num_le
  have hq := x.frac_le
  have hw := Nat.le_self_pow (by decide : (12 : ℕ) ≠ 0) (2 * (x.width+2))
  cases op with
  | fst | snd | test | same | lex => simp only [run]; omega
  | natural op => exact (runNat_cost op x.head.num x.tail.num).trans (Nat.pow_le_pow_left (by omega) _)
  | rational op => exact (runRat_cost op x.head.frac x.tail.frac).trans (Nat.pow_le_pow_left (by omega) _)
  | testN op => exact (cmpNat_cost op x.head.num x.tail.num).trans (Nat.pow_le_pow_left (by omega) _)
  | testQ op => exact (cmpRat_cost op x.head.frac x.tail.frac).trans (Nat.pow_le_pow_left (by omega) _)
  | cast => exact (ofNat_cost x.num).trans (Nat.pow_le_pow_left (by omega) _)
  | numerator => exact (numerator_cost x.frac).trans (Nat.pow_le_pow_left (by omega) _)
  | denominator => exact (denominator_cost x.frac).trans (Nat.pow_le_pow_left (by omega) _)
  | negative => exact (negative_cost x.frac).trans (Nat.pow_le_pow_left (by omega) _)
  | bits =>
    have hpow : (2 * (x.width+2))^2 ≤ (2 * (x.width+2))^12 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    apply le_trans _ hpow
    simp only [run,readNat]
    nlinarith only [hn,Nat.zero_le x.width]

theorem run_bound (op : Op) (x : D) :
    (op.run x).2 + (op.run x).1.width ≤ (x.width+2)^20 := by
  have hw := output_width op x
  have hc := run_cost op x
  rw [mul_pow] at hc
  have h := Nat.le_self_pow (by decide : (12 : ℕ) ≠ 0) (x.width+2)
  have h₁ := x.two_le_width
  have h₂ : 4116 ≤ (x.width+2)^8 :=
    le_trans (by decide : 4116 ≤ 4^8) (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ 4116 * (x.width+2)^12 := by norm_num at hc; omega
    _ ≤ (x.width+2)^8 * (x.width+2)^12 := Nat.mul_le_mul_right _ h₂
    _ = _ := (pow_add (x.width+2) 8 12).symm

end Op
end KSum.BT

namespace KSum.BT
def Poly {I : Type} (b f : I → ℕ) := ∃ d : ℕ, ∀ i, f i ≤ (b i + 2)^d

namespace Poly
variable {I J : Type} {b f g : I → ℕ}

theorem const (n : ℕ) : Poly b (fun _ => n) :=
  ⟨n,fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 (b i)) n)⟩

theorem base : Poly b b := ⟨1,fun i => by rw [pow_one]; exact Nat.le_add_right _ _⟩

theorem mono (h : Poly b f) (e : ∀ i, g i ≤ f i) : Poly b g :=
  h.imp fun _ hr i => (e i).trans (hr i)

theorem add (h : Poly b f) (k : Poly b g) : Poly b (fun i => f i + g i) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  refine ⟨max d e+1,fun i => ?_⟩
  have a := (hd i).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d e))
  have c := (he i).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d e))
  refine (Nat.add_le_add a c).trans ?_
  rw [pow_succ,← mul_two]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem plus (h : Poly b f) (k : ℕ) : Poly b (fun i => f i + k) := h.add (const k)

theorem mul (h : Poly b f) (k : Poly b g) : Poly b (fun i => f i * g i) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  exact ⟨d+e,fun i => by rw [pow_add]; exact Nat.mul_le_mul (hd i) (he i)⟩

theorem pow (h : Poly b f) (n : ℕ) : Poly b (fun i => (f i)^n) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d*n,fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (hd i) n⟩

theorem scale (h : Poly b f) (k : ℕ) : Poly b (fun i => k * f i) := (const k).mul h

theorem lift (h : Poly b f) {b' : J → ℕ} (e : J → I) (hh : Poly b' (fun i => b (e i))) :
    Poly b' (fun i => f (e i)) := by
  obtain ⟨d,hd⟩ := h
  exact ((hh.plus 2).pow d).mono fun i => hd (e i)

theorem split {p : I → Prop} (h : Poly (fun i : Subtype p => b i) (fun i => f i))
    (k : Poly (fun i : {i // ¬p i} => b i) (fun i => f i)) : Poly b f := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  refine ⟨max d e, fun i => ?_⟩
  by_cases h : p i
  · exact (hd ⟨i,h⟩).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d e))
  · exact (he ⟨i,h⟩).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d e))

end Poly

class Enc (A : Type) where
  put : A → D
  inj : Function.Injective put

export Enc (put)
def size {A : Type} [Enc A] (x : A) := (put x).width

instance : Enc D := ⟨id,Function.injective_id⟩
instance : Enc ℕ := ⟨.nat,fun _ _ e => D.nat.inj e⟩
instance : Enc ℚ := ⟨.rat,fun _ _ e => D.rat.inj e⟩
instance : Enc Bool := ⟨D.flag,by intro a b h; simpa using congrArg D.test h⟩
instance : Enc Unit := ⟨fun _ => .nil,by intro a b _; cases a; cases b; rfl⟩
instance {n : ℕ} : Enc (Fin n) := ⟨fun x => .nat x.val, fun _ _ e => Fin.ext (D.nat.inj e)⟩

variable {A B : Type} [Enc A] [Enc B]

instance : Enc (A × B) where
  put q := .pair (put q.1) (put q.2)
  inj := by
    intro x y e
    obtain ⟨e₁,e₂⟩ := D.pair.inj e
    exact Prod.ext (Enc.inj e₁) (Enc.inj e₂)

def encodeList : List A → D
  | [] => .nil
  | x::xs => .pair (put x) (encodeList xs)

instance : Enc (List A) where
  put := encodeList
  inj := by
    intro x y
    induction x generalizing y with
    | nil => cases y <;> simp [encodeList]
    | cons a x ih =>
      cases y with
      | nil => simp [encodeList]
      | cons b y =>
        intro h
        obtain ⟨h₁,h₂⟩ := D.pair.inj h
        rw [Enc.inj h₁,ih h₂]

instance : Enc (Option A) where
  put
    | none => .nil
    | some x => .pair (put x) .nil
  inj := by
    intro a b
    cases a <;> cases b <;> intro h
    · rfl
    · contradiction
    · contradiction
    · exact congrArg some (Enc.inj (D.pair.inj h).1)

@[simp] theorem size_nat (n : ℕ) : size n = 3 + 2*Bits.bitLength n := rfl
@[simp] theorem size_rat (q : ℚ) : size q = 3 + 2*WordOps.ratSize q := rfl
@[simp] theorem size_fin {n : ℕ} (x : Fin n) : size x = size x.val := rfl
@[simp] theorem size_pair (a : A) (b : B) : size (a,b) = 2 + size a + size b := rfl
@[simp] theorem size_nil : size ([] : List A) = 2 := rfl
@[simp] theorem size_cons (a : A) (l : List A) : size (a::l) = 2 + size a + size l := rfl
@[simp] theorem size_none : size (none : Option A) = 2 := rfl
@[simp] theorem size_some (a : A) : size (some a) = 2 + size a + 2 := rfl

theorem size_length (l : List A) : l.length ≤ size l := by
  induction l <;> simp only [List.length_nil,List.length_cons,size_nil,size_cons] <;> omega

theorem size_mem {x : A} {l : List A} (hx : x ∈ l) : size x ≤ size l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [size_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    · have := ih h; omega

theorem size_append (l r : List A) : size (l++r)+2 = size l + size r := by
  induction l with
  | nil => simp; omega
  | cons a l ih => rw [List.cons_append,size_cons,size_cons]; omega

theorem size_list (l : List A) (n : ℕ) (hx : ∀ x ∈ l, size x ≤ n) :
    size l ≤ l.length*(2+n) + 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := ih fun x hm => hx _ (List.mem_cons_of_mem _ hm)
    have := hx a List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul,size_cons]
    omega

theorem bitLength_le (x : ℕ) : Bits.bitLength x ≤ x+1 := by
  by_cases h : x=0
  · subst x; decide
  · exact (Nat.log2_lt h).mpr (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

structure Scope where
  I : Type
  n : I → ℕ
  input : I → D
  space : Poly n (fun i => (input i).width)

abbrev Small (Γ : Scope) (f : Γ.I → ℕ) := Poly Γ.n f

def Raw (Γ : Scope) (f : Γ.I → D) := ∃ p : Code,
  (∀ i, (p.run (Γ.input i)).1 = f i) ∧ Small Γ (fun i => (p.run (Γ.input i)).2)

def Fast (Γ : Scope) {X : Γ.I → Type} [∀ i, Enc (X i)]
    (f : ∀ i, X i) := Raw Γ (fun i => put (f i))

/-- A change of environment can only supply data computed by a program. -/
structure Sub (Δ Γ : Scope) where
  atI : Δ.I → Γ.I
  bound : Small Δ (fun i => Γ.n (atI i))
  input : Raw Δ (fun i => Γ.input (atI i))

instance {Γ Δ : Scope} : CoeFun (Sub Δ Γ) (fun _ => Δ.I → Γ.I) := ⟨Sub.atI⟩

theorem bank {Γ : Scope} {g : Γ.I → D × ℕ} (h : Small Γ (fun i => (g i).2))
    (hw : ∀ i, (g i).1.width ≤ (g i).2) :
    Small Γ (fun i => (Code.pass (Γ.input i) (g i).1 (g i).2).2) :=
  h.add (((Poly.const 1).add Γ.space).add (h.mono hw))

end KSum.BT

namespace KSum.BT
variable {Γ Δ Θ : Scope}

namespace Raw
variable {f g : Γ.I → D}

theorem space (h : Raw Γ f) : Small Γ (fun i => (f i).width) := by
  obtain ⟨p,e,b⟩ := h
  refine b.mono fun i => ?_
  rw [← e i]
  exact (Nat.le_add_left _ _).trans (p.overhead _)

theorem congr (h : Raw Γ f) (he : ∀ i, f i = g i) : Raw Γ g := funext he ▸ h

theorem const (v : D) : Raw Γ (fun _ => v) :=
  ⟨.lit v,fun _ => rfl,(Poly.const 0).add (((Poly.const 1).add Γ.space).plus v.width)⟩

theorem input (Γ : Scope) : Raw Γ Γ.input :=
  ⟨.copy,fun _ => rfl,(Poly.const 0).add (((Poly.const 1).add Γ.space).add Γ.space)⟩

theorem both (a : Raw Γ f) (b : Raw Γ g) :
    Raw Γ (fun i => .pair (f i) (g i)) := by
  have w := ((Poly.const 2).add a.space).add b.space
  obtain ⟨p,hp,ap⟩ := a
  obtain ⟨q,hq,aq⟩ := b
  refine ⟨.both p q,?_,?_⟩
  · intro i
    simp only [Code.run,Code.pass,hp,hq]
  · simp only [Code.run,Code.pass,D.width_pair,hp,hq]
    exact (ap.add aq).add (((Poly.const 1).add Γ.space).add w)

theorem via (h : Raw Γ f) (u : Sub Δ Γ) : Raw Δ (fun i => f (u i)) := by
  obtain ⟨p,hp,cp⟩ := u.input
  have w := h.space.lift u u.bound
  obtain ⟨q,hq,cq⟩ := h
  refine ⟨.seq p q,?_,?_⟩
  · intro i
    simp only [Code.run,Code.pass,hp,hq]
  · simp only [Code.run,Code.pass,hp,hq]
    exact (cp.add (cq.lift u u.bound)).add (((Poly.const 1).add Δ.space).add w)

theorem atom (h : Raw Γ f) (op : Op) : Raw Γ (fun i => (op.run (f i)).1) := by
  have b := (h.space.plus 2).pow 20
  have hc := b.mono (g := fun i => (op.run (f i)).2)
    (fun i => (Nat.le_add_right _ _).trans (op.run_bound _))
  have hw := b.mono (g := fun i => (op.run (f i)).1.width)
    (fun i => (Nat.le_add_left _ _).trans (op.run_bound _))
  have total := hc.add (((Poly.const 1).add h.space).add hw)
  obtain ⟨p,hp,cp⟩ := h
  refine ⟨.seq p (.atom op),?_,?_⟩
  · intro i; simp only [Code.run,Code.pass,hp]
  · simp only [Code.run,Code.pass,hp]
    exact (cp.add total).add (((Poly.const 1).add Γ.space).add hw)
end Raw

def Sub.ident (Γ : Scope) : Sub Γ Γ := ⟨id,Poly.base,Raw.input Γ⟩
def Sub.comp (f : Sub Δ Γ) (g : Sub Θ Δ) : Sub Θ Γ :=
  ⟨fun i => f (g i),f.bound.lift g g.bound,f.input.via g⟩

abbrev Scope.on (Γ : Scope) (p : Γ.I → Prop) : Scope where
  I := Subtype p
  n i := Γ.n i
  input i := Γ.input i
  space := Γ.space.lift Subtype.val Poly.base

def Scope.restr (Γ : Scope) (p : Γ.I → Prop) : Sub (Γ.on p) Γ :=
  ⟨Subtype.val, Poly.base, Raw.input _⟩

theorem Raw.cases {p : Γ.I → Prop} [DecidablePred p] {f : Γ.I → D}
    (cond : Raw Γ (fun i => D.flag (decide (p i))))
    (yes : Raw (Γ.on p) (fun i => f i.1))
    (no : Raw (Γ.on fun i => ¬ p i) (fun i => f i.1)) : Raw Γ f := by
  obtain ⟨q,hq,cq⟩ := cond
  obtain ⟨a,ha,ca⟩ := yes
  obtain ⟨b,hb,cb⟩ := no
  let select := fun i => if p i then a.run (Γ.input i) else b.run (Γ.input i)
  have cm : Small Γ (fun i => (select i).2) := by
    apply Poly.split (p := p)
    · exact ca.mono fun i => by simp only [select,ite_eq_left i.2]; exact le_rfl
    · exact cb.mono fun i => by simp only [select,ite_eq_right i.2]; exact le_rfl
  have wm : Small Γ (fun i => (select i).1.width) := by
    refine cm.mono fun i => ?_
    unfold select; split <;> exact (Nat.le_add_left _ _).trans (Code.overhead _ _)
  refine ⟨.fork q a b,?_,?_⟩
  · intro i
    simp only [Code.run,Code.pass,hq,D.flag_test,decide_eq_true_eq]
    split
    · exact ha ⟨i,by assumption⟩
    · exact hb ⟨i,by assumption⟩
  · simp only [Code.run,Code.pass,hq,D.flag_test,decide_eq_true_eq]
    exact (cq.add cm).add (((Poly.const 1).add Γ.space).add wm)

namespace Fast
variable {A B : Γ.I → Type} [∀ i, Enc (A i)] [∀ i, Enc (B i)]

theorem raw {f : ∀ i, A i} (h : Fast Γ f) : Raw Γ (fun i => put (f i)) := h
theorem space {f : ∀ i, A i} (h : Fast Γ f) :
    Small Γ (fun i => size (f i)) := h.raw.space

theorem via {f : ∀ i, A i} (h : Fast Γ f) (u : Sub Δ Γ) :
    Fast Δ (fun i => f (u i)) := h.raw.via u

theorem congr {f g : ∀ i, A i} (h : Fast Γ f) (eq : ∀ i, f i = g i) :
    Fast Γ g := funext eq ▸ h

theorem of_put {f : ∀ i, A i} {g : ∀ i, B i} (h : Fast Γ f)
    (e : ∀ i, put (f i) = put (g i)) : Fast Γ g := h.raw.congr e

theorem const {X : Type} [Enc X] (x : X) : Fast Γ (fun _ => x) := Raw.const _

theorem pair {f : ∀ i, A i} {g : ∀ i, B i} (hf : Fast Γ f) (hg : Fast Γ g) :
    Fast Γ (fun i => (f i,g i)) := hf.raw.both hg.raw

theorem fst {f : ∀ i, A i × B i} (hf : Fast Γ f) :
    Fast Γ (fun i => (f i).1) := hf.raw.atom .fst
theorem snd {f : ∀ i, A i × B i} (hf : Fast Γ f) :
    Fast Γ (fun i => (f i).2) := hf.raw.atom .snd

theorem nil : Fast Γ (fun i => ([] : List (A i))) := Raw.const D.nil
theorem cons {f : ∀ i, A i} {g : ∀ i, List (A i)} (hf : Fast Γ f) (hg : Fast Γ g) :
    Fast Γ (fun i => f i :: g i) := hf.raw.both hg.raw

theorem none : Fast Γ (fun i => (Option.none : Option (A i))) := Raw.const D.nil
theorem some {f : ∀ i, A i} (hf : Fast Γ f) :
    Fast Γ (fun i => Option.some (f i)) := hf.raw.both (Raw.const .nil)

theorem test {f : ∀ i, A i} (h : Fast Γ f) :
    Fast Γ (fun i => (put (f i)).test) := h.raw.atom .test

theorem eq [∀ i, DecidableEq (A i)] {f g : ∀ i, A i} (hf : Fast Γ f) (hg : Fast Γ g) :
    Fast Γ (fun i => decide (f i = g i)) := by
  apply ((hf.pair hg).raw.atom .same).congr
  intro i
  change D.flag (decide ((put (f i)).tape = (put (g i)).tape)) = D.flag (decide (f i = g i))
  simp only [D.tape_injective.eq_iff,Enc.inj.eq_iff]

theorem branch {p : Γ.I → Prop} [DecidablePred p] {f : ∀ i, A i}
    (hp : Fast Γ (fun i => decide (p i)))
    (hy : Fast (Γ.on p) (fun i => f i.1))
    (hn : Fast (Γ.on fun i => ¬ p i) (fun i => f i.1)) :
    Fast Γ f := Raw.cases (p := p) hp hy hn

theorem ite {p : Γ.I → Prop} [DecidablePred p] {f g : ∀ i, A i}
    (hp : Fast Γ (fun i => decide (p i))) (hf : Fast Γ f) (hg : Fast Γ g) :
    Fast Γ (fun i => if p i then f i else g i) := by
  apply branch hp
  · exact (hf.via (Γ.restr p)).congr fun i => (ite_eq_left i.property).symm
  · exact (hg.via (Γ.restr fun i => ¬ p i)).congr fun i => (ite_eq_right i.property).symm

end Fast

end KSum.BT

namespace KSum.BT
open WordOps

variable {Γ Δ : Scope}

namespace Fast

theorem apply_op {A B : Γ.I → Type} [∀ i, Enc (A i)] [∀ i, Enc (B i)]
    {x : ∀ i, A i} (hx : Fast Γ x) (op : Op) {y : ∀ i, B i}
    (h : ∀ i, (op.run (put (x i))).1 = put (y i)) : Fast Γ y :=
  (hx.raw.atom op).congr h

theorem nat_op {f g : Γ.I → ℕ} (h : Fast Γ f) (k : Fast Γ g) (p : NatOp) :
    Fast Γ (fun i => p.eval (f i) (g i)) :=
  (h.pair k).apply_op (.natural p) fun _ => congrArg D.nat (runNat_fst p _ _)

theorem rat_op {f g : Γ.I → ℚ} (h : Fast Γ f) (k : Fast Γ g) (p : RatOp) :
    Fast Γ (fun i => p.eval (f i) (g i)) :=
  (h.pair k).apply_op (.rational p) fun _ => congrArg D.rat (runRat_fst p _ _)

theorem nat_test {f g : Γ.I → ℕ} (h : Fast Γ f) (k : Fast Γ g) (p : NatCmp) :
    Fast Γ (fun i => p.eval (f i) (g i)) :=
  (h.pair k).apply_op (.testN p) fun _ => congrArg D.flag (cmpNat_fst p _ _)

theorem rat_test {f g : Γ.I → ℚ} (h : Fast Γ f) (k : Fast Γ g) (p : RatCmp) :
    Fast Γ (fun i => p.eval (f i) (g i)) :=
  (h.pair k).apply_op (.testQ p) fun _ => congrArg D.flag (cmpRat_fst p _ _)

theorem nadd {f g : Γ.I → ℕ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => f i + g i) := h.nat_op k .add

theorem nsub {f g : Γ.I → ℕ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => f i - g i) := h.nat_op k .sub

theorem nmul {f g : Γ.I → ℕ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => f i * g i) := h.nat_op k .mul

theorem ndiv {f g : Γ.I → ℕ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => f i / g i) := h.nat_op k .div

theorem nmod {f g : Γ.I → ℕ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => f i % g i) := h.nat_op k .mod

theorem nmin {f g : Γ.I → ℕ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => min (f i) (g i)) := h.nat_op k .min

theorem nmax {f g : Γ.I → ℕ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => max (f i) (g i)) := h.nat_op k .max

theorem nle {f g : Γ.I → ℕ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => decide (f i ≤ g i)) := h.nat_test k .le

theorem nlt {f g : Γ.I → ℕ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => decide (f i < g i)) := h.nat_test k .lt

theorem qadd {f g : Γ.I → ℚ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => f i + g i) := h.rat_op k .add

theorem qsub {f g : Γ.I → ℚ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => f i - g i) := h.rat_op k .sub

theorem qmul {f g : Γ.I → ℚ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => f i * g i) := h.rat_op k .mul

theorem qdiv {f g : Γ.I → ℚ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => f i / g i) := h.rat_op k .div

theorem qle {f g : Γ.I → ℚ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => decide (f i ≤ g i)) := h.rat_test k .le

theorem qlt {f g : Γ.I → ℚ} (h : Fast Γ f) (k : Fast Γ g) :
    Fast Γ (fun i => decide (f i < g i)) := h.rat_test k .lt

theorem cast {f : Γ.I → ℕ} (h : Fast Γ f) : Fast Γ (fun i => (f i : ℚ)) :=
  h.apply_op .cast fun _ => congrArg D.rat (WordOps.ofNat_fst _)

theorem num {f : Γ.I → ℚ} (h : Fast Γ f) : Fast Γ (fun i => (f i).num.natAbs) :=
  h.apply_op .numerator fun _ => congrArg D.nat (WordOps.numerator_fst _)

theorem den {f : Γ.I → ℚ} (h : Fast Γ f) : Fast Γ (fun i => (f i).den) :=
  h.apply_op .denominator fun _ => congrArg D.nat (WordOps.denominator_fst _)

theorem negTest {f : Γ.I → ℚ} (h : Fast Γ f) : Fast Γ (fun i => decide ((f i).num < 0)) :=
  h.apply_op .negative fun _ => congrArg D.flag (WordOps.negative_fst _)

theorem bits {f : Γ.I → ℕ} (h : Fast Γ f) :
    Fast Γ (fun i => Bits.bitLength (f i)) := h.apply_op .bits fun _ => rfl

theorem cond {A : Γ.I → Type} [∀ i, Enc (A i)] {b : Γ.I → Bool}
    (h : Fast Γ b) {f g : ∀ i, A i} (a : Fast Γ f) (d : Fast Γ g) :
    Fast Γ (fun i => if b i then f i else g i) :=
  Fast.ite (p := fun i => b i = true) (h.congr fun i => by simp) a d

theorem bnot {b : Γ.I → Bool} (h : Fast Γ b) : Fast Γ (fun i => !(b i)) :=
  (h.cond (const false) (const true)).congr (fun i => by cases b i <;> rfl)

theorem band {b c : Γ.I → Bool} (h : Fast Γ b) (k : Fast Γ c) :
    Fast Γ (fun i => b i && c i) :=
  (h.cond k (const false)).congr fun i => by cases b i <;> rfl

theorem bor {b c : Γ.I → Bool} (h : Fast Γ b) (k : Fast Γ c) :
    Fast Γ (fun i => b i || c i) :=
  (h.cond (const true) k).congr fun i => by cases b i <;> rfl

theorem decideAnd {p q : Γ.I → Prop} [DecidablePred p] [DecidablePred q]
    (h : Fast Γ (fun i => decide (p i))) (k : Fast Γ (fun i => decide (q i))) :
    Fast Γ (fun i => decide (p i ∧ q i)) := (h.band k).congr fun i => by simp

theorem decideNot {p : Γ.I → Prop} [DecidablePred p] (h : Fast Γ (fun i => decide (p i))) :
    Fast Γ (fun i => decide (¬p i)) := h.bnot.congr fun i => by simp

theorem val {n : Γ.I → ℕ} {f : ∀ i, Fin (n i)} (h : Fast Γ f) :
    Fast Γ (fun i => (f i).val) := h.of_put fun _ => rfl

theorem fin {n : Γ.I → ℕ} {f : ∀ i, Fin (n i)}
    (h : Fast Γ (fun i => (f i).val)) : Fast Γ f := h.of_put fun _ => rfl

theorem piecewise {A : Γ.I → Type} [∀ i, Enc (A i)] (p : Γ.I → Prop) [DecidablePred p]
    (hp : Fast Γ (fun i => decide (p i))) {f : ∀ i, A i}
    (yes : ∀ {Δ : Scope} (u : Sub Δ Γ), (∀ i, p (u i)) → Fast Δ (fun i => f (u i)))
    (no : ∀ {Δ : Scope} (u : Sub Δ Γ), (∀ i, ¬p (u i)) → Fast Δ (fun i => f (u i))) :
    Fast Γ f :=
  Fast.branch hp (yes (Γ.restr p) fun i => i.2) (no (Γ.restr fun i => ¬ p i) fun i => i.2)

variable {A B : Γ.I → Type} [∀ i, Enc (A i)] [∀ i, Enc (B i)]

theorem isSome {f : ∀ i, Option (A i)} (h : Fast Γ f) :
    Fast Γ (fun i => (f i).isSome) :=
  h.test.congr fun i => by cases f i <;> rfl

theorem get {f : ∀ i, Option (A i)} (h : Fast Γ f) (e : ∀ i, (f i).isSome) :
    Fast Γ (fun i => (f i).get (e i)) := by
  apply h.apply_op .fst
  intro i
  suffices ∀ z : Option (A i), ∀ hz : z.isSome, (Op.fst.run (put z)).1 = put (z.get hz) from
    this _ (e i)
  intro z
  cases z with
  | none => intro h; contradiction
  | some => exact fun _ => rfl

theorem optionCases {f : ∀ i, Option (A i)} (h : Fast Γ f) {z : ∀ i, B i}
    (no : ∀ {Δ : Scope} (u : Sub Δ Γ), (∀ i, f (u i) = Option.none) →
      Fast Δ (fun i => z (u i)))
    (yes : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)),
      Fast Δ x → (∀ i, f (u i) = Option.some (x i)) → Fast Δ (fun i => z (u i))) :
    Fast Γ z := by
  refine piecewise (fun i => (f i).isSome = true)
    (h.isSome.congr fun i => by simp) ?_ ?_
  · intro Δ u hx
    exact yes u _ ((h.via u).get hx) fun _ => (Option.some_get _).symm
  · intro Δ u hx
    exact no u (fun i => by simpa only [Option.not_isSome_iff_eq_none] using hx i)

theorem optionMap {f : ∀ i, Option (A i)} (h : Fast Γ f) (g : ∀ i, A i → B i)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)),
      Fast Δ x → (∀ i, f (u i) = Option.some (x i)) →
      Fast Δ (fun i => g (u i) (x i))) :
    Fast Γ (fun i => (f i).map (g i)) := by
  apply h.optionCases
  · intro Δ u hn
    exact (Fast.none (A := fun i => B (u i))).congr fun i => by rw [hn i]; rfl
  · intro Δ u x hx he
    exact (step u x hx he).some.congr fun i => by rw [he i]; rfl

theorem optionBind {f : ∀ i, Option (A i)} (h : Fast Γ f) (g : ∀ i, A i → Option (B i))
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)),
      Fast Δ x → (∀ i, f (u i) = Option.some (x i)) →
      Fast Δ (fun i => g (u i) (x i))) :
    Fast Γ (fun i => (f i).bind (g i)) := by
  apply h.optionCases
  · intro Δ u hn
    exact (Fast.none (A := fun i => B (u i))).congr fun i => by rw [hn i]; rfl
  · intro Δ u x hx he
    exact (step u x hx he).congr fun i => by rw [he i]; rfl

theorem getD {f : ∀ i, Option (A i)} (h : Fast Γ f)
    {d : ∀ i, A i} (hd : Fast Γ d) : Fast Γ (fun i => (f i).getD (d i)) := by
  apply h.optionCases
  · intro Δ u hn
    exact (hd.via u).congr fun i => by rw [hn i]; rfl
  · intro Δ u x hx he
    exact hx.congr fun i => by rw [he i]; rfl

end Fast
end KSum.BT

namespace KSum.BT
namespace Raw

theorem invoke {Γ : Scope} {f g : Γ.I → D} (hf : Raw Γ f) (a : Code)
    (he : ∀ i, (a.run (f i)).1 = g i)
    (ht : Small Γ (fun i => (a.run (f i)).2)) : Raw Γ g := by
  have hw : Small Γ (fun i => (a.run (f i)).1.width) :=
    ht.mono (fun i => (Nat.le_add_left ..).trans (a.overhead _))
  obtain ⟨p,hp,cp⟩ := hf
  refine ⟨.seq p a,?_,?_⟩
  · intro i; simp only [Code.run,Code.pass,hp,he]
  · rw [show (fun i => (Code.run (.seq p a) (Γ.input i)).2) =
      (fun i => (p.run (Γ.input i)).2 + (a.run (f i)).2 +
        (1 + (Γ.input i).width + (a.run (f i)).1.width)) by
        funext i; rw [Code.run,hp]; rfl]
    exact (cp.add ht).add (((Poly.const 1).add Γ.space).add hw)
end Raw

namespace Iter
theorem size_index {i n : ℕ} (h : i ≤ n) : size i ≤ 5+2*n := by
  rw [size_nat]
  have := bitLength_le i
  omega

theorem cost {A : Type} [Enc A] (env : D) (a : ℕ → A) (n gas m : ℕ) (body : Code)
    (hs : ∀ i ≤ n, size (a i) ≤ m)
    (step : ∀ i < n,
      let r := body.run (.pair env (.pair (.nat i) (put (a i))))
      r.1 = put (a (i+1)) ∧ r.2 ≤ gas) :
    let ans := Code.times body.run env (put (a 0)) n
    ans.1 = put (a n) ∧
    ans.2 ≤ (n+1) * (10+env.width+2*m+2*n+gas) := by
  let fee := 10+env.width+2*m+2*n+gas
  have sup (i : ℕ) (hi : i ≤ n) :
      gas + (1+(D.pair env (.pair (put (a 0)) (.nat i))).width+
        (put (a i)).width) ≤ fee := by
    have ht := hs 0 (Nat.zero_le _)
    have hv := hs i hi
    have hx : (D.nat i).width ≤ 5+2*n := size_index hi
    unfold size at *
    simp only [D.width_pair]
    unfold fee
    omega
  have go (j : ℕ) (hj : j ≤ n) :
      (Code.times body.run env (put (a 0)) j).1 = put (a j) ∧
      (Code.times body.run env (put (a 0)) j).2 ≤ (j+1)*fee := by
    induction j with
    | zero =>
      refine ⟨rfl,?_⟩
      rw [zero_add,one_mul]
      exact (Nat.add_le_add_right (Nat.zero_le gas) _).trans (sup _ hj)
    | succ j ih =>
      obtain ⟨eq,le⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨he,hb⟩ := step j hj
      simp only [Code.times,Code.pass,eq,he]
      refine ⟨trivial,?_⟩
      rw [Nat.succ_mul (j+1), Nat.add_assoc]
      exact Nat.add_le_add le ((Nat.add_le_add_right hb _).trans (sup _ hj))
  exact go n le_rfl

end Iter

variable {Γ Δ : Scope}
theorem Poly.down {f : Γ.I → ℕ} (h : Small Γ f) (u : Sub Δ Γ) :
    Small Δ (fun i => f (u i)) := h.lift u u.bound
namespace Fast
variable {A : Γ.I → Type} [∀ i, Enc (A i)] {n : Γ.I → ℕ}
def IterBound (Γ : Scope) {A : Γ.I → Type} [∀ i, Enc (A i)] (n : Γ.I → ℕ)
    (z : ∀ i, ℕ → A i) :=
  ∃ m, Small Γ m ∧ ∀ i j, j ≤ n i → size (z i j) ≤ m i
theorem iter (hn : Fast Γ n) (sn : Small Γ n)
    (z : ∀ i, ℕ → A i) (start : Fast Γ (fun i => z i 0))
    (space : IterBound Γ n z)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (j : Δ.I → ℕ), Fast Δ j →
      (∀ i, j i < n (u i)) → Fast Δ (fun i => z (u i) (j i)) →
      Fast Δ (fun i => z (u i) (j i + 1))) :
    Fast Γ (fun i => z i (n i)) := by
  obtain ⟨m,sm,hm⟩ := space
  let I := Σ i : Γ.I, Fin (n i)
  let r := fun x : I => x.1
  let j := fun x : I => x.2.val
  let Δ : Scope := {
    I := I
    n := fun x => Γ.n (r x)
    input := fun x => .pair (Γ.input (r x)) (.pair (.nat (j x)) (put (z (r x) (j x))))
    space := by
      have base : Poly (fun x => Γ.n (r x)) (fun x => Γ.n (r x)) := Poly.base
      have js : Poly (fun x => Γ.n (r x)) (fun x => (D.nat (j x)).width) :=
        ((Poly.const 5).add ((sn.lift r base).scale 2)).mono
          fun x => Iter.size_index (Fin.isLt x.2).le
      have hs := (sm.lift r base).mono (g := fun x => size (z (r x) (j x)))
        (fun x => hm (r x) (j x) x.2.isLt.le)
      exact ((Poly.const 2).add (Γ.space.lift r base)).add (((Poly.const 2).add js).add hs) }
  let u : Sub Δ Γ := ⟨r,Poly.base,(Raw.input Δ).atom .fst⟩
  have fj : Fast Δ j := ((Raw.input Δ).atom .snd).atom .fst
  have fz : Fast Δ (fun x => z (u x) (j x)) := ((Raw.input Δ).atom .snd).atom .snd
  obtain ⟨body,hval,d,hd⟩ := step u j fj (fun x => x.2.isLt) fz
  let gas := fun i => (Γ.n i+2)^d
  have sg : Small Γ gas := (Poly.base.plus 2).pow d
  have he (i) := Iter.cost (Γ.input i) (z i) (n i) (gas i) (m i) body (hm i)
    (fun l h => ⟨hval ⟨i,l,h⟩,hd ⟨i,l,h⟩⟩)
  have src := (Raw.input Γ).both (start.raw.both hn.raw)
  refine src.invoke (.iter body) (fun i => (he i).1) ?_
  have c := ((sn.plus 1).mul (((((Poly.const 10).add Γ.space).add (sm.scale 2)).add
    (sn.scale 2)).add sg))
  have hspace := sm.mono (g := fun i => size (z i (n i))) (fun i => hm i _ le_rfl)
  refine (c.add (((Poly.const 1).add src.space).add hspace)).mono fun i => ?_
  obtain ⟨eq,hc⟩ := he i
  exact Nat.add_le_add hc (Nat.add_le_add_left (congrArg D.width eq).le _)
end Fast

end KSum.BT
