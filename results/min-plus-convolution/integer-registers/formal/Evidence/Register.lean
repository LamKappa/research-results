import RealT4.PhysicalAP

/-! A wide integer transducer. No digit read on an auxiliary value.
A shift is implemented by a counted loop of additions. All divisions
in schedule construction are on ordinary indices. -/
namespace Evidence.Register
open RealT4

def twice : ℕ → ℤ → ℤ
  | 0,z => z
  | k+1,z => let w := twice k z; w+w

theorem twice_eq (k : ℕ) (x : ℤ) : twice k x = (2:ℤ)^k*x := by
  induction k with
  | zero => simp [twice]
  | succ k ih => rw [twice,ih,pow_succ]; ring

def targets (b : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | l+1 =>
    let state := targets b l
    let x := twice b state.1
    (x+x,state.2+x)

def takeBits (H : ℤ) (x : ℤ) : ℕ → ℕ × ℤ
  | 0 => (0,x)
  | k+1 =>
    let z := takeBits H x k
    let a := z.2+z.2
    if a < H then (z.1+z.1,a) else (z.1+z.1+1,a-H)

def peel (k bias : ℕ) (H : ℤ) : ℕ → ℤ → List ℤ
  | 0,_ => []
  | l+1,r =>
    let a := takeBits H r k
    ((a.1 : ℤ)-bias) :: peel k bias H l a.2

def unpack (b l : ℕ) (Z : ℤ) : List ℤ :=
  let t := targets b l
  (peel (b+1) (2^b) t.1 l (Z+t.2)).reverse

theorem embedTargets (b l : ℕ) :
    thresholds b 1 l = (((targets b l).1:ℝ),((targets b l).2:ℝ)) := by
  induction l with
  | zero => simp [thresholds,targets]
  | succ l ih =>
    simp only [thresholds, targets, ih, sh_spec, twice_eq]
    push_cast
    rfl

theorem embedTake (H x : ℤ) (k : ℕ) :
    pop k H x = ((takeBits H x k).1, ((takeBits H x k).2:ℝ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pop_succ,ih,takeBits,popBit]
    dsimp only
    simp only [← Int.cast_add,Int.cast_lt]
    split <;> simp [Int.cast_sub]

theorem embedPeel (k bias : ℕ) (H : ℤ) (l : ℕ) (x : ℤ) :
    read k bias H l x = peel k bias H l x := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih => simp only [RealT4.read,peel,embedTake,ih]; rfl

theorem decode_ok {b l : ℕ} {x : ℤ} {c : ℕ → ℤ}
    (h : (x:ℝ) = Lane.atScale (b+1) l c)
    (hc : ∀ i < l, (c i).natAbs < 2^b) :
    unpack b l x = (List.range l).map c := by
  have hv : ∀ a ∈ Lane.tape l c, a.natAbs < 2^b := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    exact hc i (List.mem_range.mp hi)
  have hh := decode_all (show (0:ℝ) < 1 from zero_lt_one) (Lane.tape l c) hv
  rw [show (Lane.tape l c).length = l by simp [Lane.tape],one_mul,← show (x : ℝ) = val (b+1) (Lane.tape l c) from h,
    decode, embedTargets] at hh
  dsimp only at hh
  rw [← Int.cast_add,embedPeel] at hh
  unfold unpack
  dsimp only
  rw [hh, Lane.tape,List.reverse_reverse]

/-- Ordinary control counts, wide instructions and streamed memory operations.
The word width surcharge is applied by the caller. -/
def decodeSteps (b l : ℕ) := 16 + b + l*(32+20*(b+1))

def horner (k : ℕ) (v : ℕ → ℤ) (s : ℕ) :=
  (List.range s).foldr (fun i z => twice k z + v i) 0

theorem horner_eq (k : ℕ) (v : ℕ → ℤ) (s : ℕ) :
    horner k v s = ∑ i ∈ Finset.range s, (2:ℤ)^(k*i)*v i := by
  suffices aux : ∀ y, (List.range s).foldr (fun i z => twice k z + v i) y =
      (2:ℤ)^(k*s)*y + ∑ i ∈ Finset.range s, (2:ℤ)^(k*i)*v i by
    simpa [horner] using aux 0
  induction s with
  | zero => simp
  | succ s ih =>
    intro y
    rw [List.range_succ,List.foldr_append]
    simp only [List.foldr_cons,List.foldr_nil]
    rw [ih,twice_eq,Finset.sum_range_succ,Nat.mul_succ,pow_add]
    ring

end Evidence.Register
