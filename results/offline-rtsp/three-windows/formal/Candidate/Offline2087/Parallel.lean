import Std

/-! Exact 128-bit lanes in unbounded naturals. Every identity below is
proved for all list lengths. No native code or unchecked arithmetic. -/
namespace Offline2087.Price
abbrev radix : Nat := 2^128
abbrev guardBit : Nat := 2^127

theorem radix_step {a b X Y : Nat} (ha : a < radix) (hb : b < radix) :
    (a + radix*X) &&& (b + radix*Y) = (a &&& b) + radix*(X &&& Y) := by
  have pos : 0 < radix := by decide +kernel
  rw [← Nat.mod_add_div ((a+radix*X) &&& (b+radix*Y)) radix]
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow]
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ pos,Nat.add_mul_div_left _ _ pos,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb]
  simp

theorem flag (x : Nat) (h : x < radix) :
    x &&& guardBit = if guardBit ≤ x then guardBit else 0 := by
  rw [← Nat.mod_add_div (x &&& guardBit) guardBit]
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.mod_self,Nat.div_self (by decide +kernel)]
  rw [Nat.and_zero,Nat.zero_add,Nat.and_one_is_mod]
  have z : x / guardBit < 2 := (Nat.div_lt_iff_lt_mul (by decide +kernel)).mpr h
  rw [Nat.mod_eq_of_lt z]
  split
  · next k =>
      have h1 : 1 ≤ x / guardBit := (Nat.le_div_iff_mul_le (by decide +kernel)).mpr (by rwa [Nat.one_mul])
      rw [show x / guardBit = 1 by omega,Nat.mul_one]
  · next k => rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge k),Nat.mul_zero]

variable {I : Type} {l : List I} {a b : I → Nat}

def pack (a : I → Nat) : List I → Nat
  | [] => 0
  | x :: xs => a x + radix * pack a xs

def guards (l : List I) := pack (fun _ => guardBit) l
def flags (G A B : Nat) := (G + A - B) &&& G
def select (G A B : Nat) :=
  let d := G + A - B
  let f := d &&& G
  B + (d &&& (f - f / guardBit))

def Small (l : List I) (a : I → Nat) := ∀ i ∈ l, a i < guardBit

theorem pack_zero (l : List I) : pack (fun _ => 0) l = 0 := by
  induction l <;> simp_all [pack]

theorem same (eq : ∀ i ∈ l, a i = b i) : pack a l = pack b l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [pack,pack,eq v (.head _),ih (fun x h => eq x (.tail _ h))]

theorem add (l : List I) (a b : I → Nat) :
    pack a l + pack b l = pack (fun x => a x + b x) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [pack,←ih,Nat.mul_add];omega

theorem scale (l : List I) (a : I → Nat) (c : Nat) :
    c * pack a l = pack (fun x => c * a x) l := by
  induction l with
  | nil => exact Nat.mul_zero _
  | cons i l ih =>
    simp only [pack,←ih,Nat.mul_add]
    rw [Nat.mul_left_comm c radix]

theorem subtract (h : ∀ i ∈ l, b i ≤ a i) :
    pack a l - pack b l = pack (fun i => a i - b i) l := by
  have eq : pack (fun i => a i-b i) l + pack b l = pack a l := by
    rw [add]
    induction l with
    | nil => rfl
    | cons v l ih =>
      have e := ih (fun u z => h _ (.tail _ z))
      rw [pack,pack,Nat.sub_add_cancel (h v (.head _)),e]
  omega

theorem pairAND (ha : ∀ i ∈ l, a i < radix) (hb : ∀ i ∈ l, b i < radix) :
    pack a l &&& pack b l = pack (fun i => a i &&& b i) l := by
  induction l with
  | nil => simp [pack]
  | cons i l ih =>
    rw [pack,pack,pack,radix_step (ha i (.head _)) (hb i (.head _)),
      ih (fun j h => ha j (.tail _ h)) (fun j h => hb j (.tail _ h))]

theorem diff (ha : Small l a) (hb : Small l b) :
    guards l + pack a l - pack b l = pack (fun i => guardBit + a i - b i) l ∧
    ∀ i ∈ l, guardBit + a i - b i < radix := by
  unfold guards;rw [add]
  have q : ∀ i ∈ l, b i ≤ guardBit+a i := fun i m => by have := hb i m;omega
  refine ⟨subtract q,fun i m => ?_⟩
  have := ha i m
  have : radix = 2*guardBit := by decide +kernel
  omega

theorem flag_series (ha : Small l a) (hb : Small l b) :
    flags (guards l) (pack a l) (pack b l) =
      pack (fun i => (if b i ≤ a i then 1 else 0)*guardBit) l := by
  obtain ⟨e,d⟩ := diff ha hb
  unfold flags
  rw [e,guards,pairAND d (show ∀ _ ∈ l, guardBit < radix from fun _ _ => by decide +kernel)]
  apply same
  intro i h
  rw [flag _ (d i h)];split <;> split <;> omega

theorem all_iff (ha : Small l a) (hb : Small l b) :
    flags (guards l) (pack a l) (pack b l) = guards l ↔ ∀ i ∈ l, b i ≤ a i := by
  rw [flag_series ha hb]
  clear ha hb
  induction l with
  | nil => simp [pack,guards]
  | cons x l ih =>
    rw [show guards (x::l) = guardBit+radix*guards l by rfl,pack]
    rw [List.forall_mem_cons,← ih]
    rw [show radix = 340282366920938463463374607431768211456 by decide +kernel,
      show guardBit = 170141183460469231731687303715884105728 by decide +kernel]
    split <;> omega

theorem select_spec (ha : Small l a) (hb : Small l b) :
    select (guards l) (pack a l) (pack b l) = pack (fun i => max (a i) (b i)) l := by
  let q := fun i => if b i ≤ a i then 1 else (0:Nat)
  let f := flags (guards l) (pack a l) (pack b l)
  have f_eq : f = guardBit * pack q l := by
    rw [scale];unfold f
    rw [flag_series ha hb]
    apply congrArg (fun v => pack v l)
    funext i;exact Nat.mul_comm .. 
  have f_low : f - f / guardBit = pack (fun i => (guardBit-1)*q i) l := by
    rw [f_eq,Nat.mul_div_cancel_left _ (by decide +kernel),←scale,Nat.sub_mul,Nat.one_mul]
  obtain ⟨e,d⟩ := diff ha hb
  have low : ∀ i ∈ l, (guardBit-1)*q i < radix := by
    intro i _;unfold q;split <;> decide +kernel
  change pack b l + ((guards l+pack a l-pack b l) &&& (f-f/guardBit)) = _
  rw [f_low,e,pairAND d low,add]
  apply same
  intro i hi
  · have ax := ha i hi
    have bx := hb i hi
    have val : b i + ((guardBit+a i-b i) &&& ((guardBit-1)*q i)) = max (a i) (b i) := by
      unfold q
      split
      · rw [Nat.mul_one,Nat.and_two_pow_sub_one_eq_mod]
        rw [show guardBit+a i-b i = (a i-b i)+guardBit by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a i - b i < guardBit)]
        omega
      · rw [Nat.mul_zero,Nat.and_zero];omega
    exact val

end Offline2087.Price
