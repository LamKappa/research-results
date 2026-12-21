import Word3.Across

/-! Integer input transforms. A fixed transform may be cleared of
denominators using a single common scale. The stored entries, including
negative ones, are always genuine integers. -/
noncomputable section
namespace Word3.Banks
open Contraction Transform Blocks IntegerTable
open scoped Classical

variable {G W I X : Type} [Fintype W] [DecidableEq G] {op : G → G → G}

structure Map (K : Kernel G W op) where
  front : W → G → ℤ
  back : G → W → ℤ
  scale : ℕ
  pos : 0 < scale
  he : ∀ i a, (front i a:ℚ) = K.input i a
  hd : ∀ c i, (back c i:ℚ) = scale*K.out c i

variable {K : Kernel G W op}

def Map.axes (M : Map K) (I : Type) [Fintype I] [DecidableEq I] : Map (K.power I) where
  front w a := ∏ i, M.front (w i) (a i)
  back c w := ∏ i, M.back (c i) (w i)
  scale := M.scale ^ Fintype.card I
  pos := Nat.pow_pos M.pos
  he a b := by simp only [Int.cast_prod, M.he, Kernel.power]
  hd a b := by simp only [Int.cast_prod,M.hd, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Nat.cast_pow, Kernel.power]

def signed : Map binary where
  front w a := if w && a then -1 else 1
  back c w := if w && c then -1 else 1
  scale := 2
  pos := by decide
  he w a := by cases w <;> cases a <;> norm_num [binary,sign]
  hd c w := by cases w <;> cases c <;> norm_num [binary,sign]

theorem exists_prime_map (p : ℕ) [NeZero p] : Nonempty (Map (primeAxis p)) := by
  obtain ⟨d,hd,t,ht⟩ := Denom.clear2 (primeAxis p).out
  refine ⟨⟨fun i a => (i.val:ℤ)^a.val,t,d,hd,?_,ht⟩⟩
  intro i a
  simp [primeAxis,node]

variable [Fintype G]

def fwd (M : Map K) (x : G → ℤ) (w : W) : ℤ := ∑ i, x i * M.front w i
def rev (M : Map K) (y : W → ℤ) (c : G) : ℤ := ∑ i, y i * M.back c i

theorem fwd_val (M : Map K) (x : G → ℤ) (w : W) :
    (fwd M x w : ℚ) = forward K (fun i => (x i:ℚ)) w := by
  simp [fwd,forward,M.he]

omit [Fintype G] in
theorem rev_val (M : Map K) (y : W → ℤ) (c : G) :
    (rev M y c : ℚ) = M.scale * ∑ i, (y i:ℚ)*K.out c i := by
  simp only [rev,Int.cast_sum,Int.cast_mul,M.hd,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem convolution (M : Map K) (x y : G → ℤ) (c : G) :
    rev M (fun i => fwd M x i * fwd M y i) c =
      (M.scale:ℤ)*(∑ a, ∑ b, if op a b = c then x a * y b else 0) := by
  apply Int.cast_injective (α := ℚ)
  rw [rev_val]
  simp only [Int.cast_mul,fwd_val,ordinary_eq,ordinary,Int.cast_sum,apply_ite Int.cast,
    Int.cast_zero,Int.cast_natCast]

variable {S D E : Type} [Fintype S] [Fintype D] [Fintype E] [Fintype X]
  [DecidableEq S] [DecidableEq D] {plus : D → D → D} {merge : S → S → S}
  {P : Kernel D E plus} {Q : Kernel S W merge}

def pool (M : Map P) (N : Map Q) (y : X → D → ℤ) (p : X → S) (w : W) (z : E) :=
  ∑ i, N.front w (p i) * fwd M (y i) z

omit [Fintype S] in
theorem pool_val (M : Map P) (N : Map Q) (y : X → D → ℤ) (p : X → S) (w : W) (z : E) :
    (pool M N y p w z : ℚ) = right P Q (fun i j => (y i j:ℚ)) p w z := by
  simp [pool, right, N.he, fwd_val]

end Word3.Banks
