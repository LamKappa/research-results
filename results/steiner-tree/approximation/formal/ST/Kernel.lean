/-!
Small kernel-reduction program for finite non-negative linear combinations.
There are 48 price lanes and one independent lane for the total weight.
A weight code uses 10 low bits for the index and 40 for the coefficient.
Unlicensed rows make zero contribution. Exhausted fuel ignores any tail.
-/
namespace ST.Kernel

def radix : Nat := 4951760157141521099596496896
def high : Nat := 2475880078570760549798248448
def bias : Nat := 8796093022208
def scale : Nat := 1000000000000
def width : Nat := 1099511627776
def stride : Nat := 1125899906842624

def total (bank : Nat → Nat) (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1,x => if x == 0 then 0 else
    let i := x % 1024
    let w := x / 1024 % width
    (if a.testBit i then bank i * w else 0) + total bank a n (x / stride)

structure Data where
  bank : Nat → Nat
  offset : Nat
  mask : Nat

def passes (d : Data) (a x : Nat) : Bool :=
  let t := total d.bank a 18 x
  t % radix == scale && (t+d.offset) &&& d.mask == d.mask

def enable (a i k : Nat) : Nat :=
  a ||| ((if k = 4 then 3 else 1) <<< (31+i*6+k))

inductive Check
  | done (x : Nat)
  | split (i : Nat) (c₀ c₁ c₂ c₃ c₄ : Check)

def accepted (d : Data) (a : Nat) : Check → Bool
  | .done x => passes d a x
  | .split i t u v w z => decide (i < 128) &&
    accepted d (enable a i 0) t && accepted d (enable a i 1) u &&
    accepted d (enable a i 2) v && accepted d (enable a i 3) w &&
    accepted d (enable a i 4) z

def start : Nat := 2^799 + 2^31 - 1

end ST.Kernel

namespace ST.Kernel
def Certifies (d : Data) (a : Nat) : Prop := ∃ p, accepted d a p = true

theorem split_proof {d : Data} (a i : Nat) (hi : i < 128)
    (p : Certifies d (enable a i 0)) (q : Certifies d (enable a i 1))
    (r : Certifies d (enable a i 2)) (s : Certifies d (enable a i 3))
    (t : Certifies d (enable a i 4)) : Certifies d a := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  obtain ⟨r,hr⟩ := r
  obtain ⟨s,hs⟩ := s
  obtain ⟨t,ht⟩ := t
  exact ⟨.split i p q r s t, by simp only [accepted,decide_eq_true hi,hp,hq,hr,hs,ht]; rfl⟩
end ST.Kernel
