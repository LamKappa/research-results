import BOne.PackedDigit

/-! Reading a layer at a time from a packed bucket. A true zero
coefficient still has a nonzero digit. Targets only require their
colour to occur in one of the layers. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace BOne.Pockets
open Finset

def read (P W : ℕ) (v : ℤ) (j : ℕ) : ℕ × ℤ :=
  let u := digit (base P W) v.toNat j
  if P = 1 then (0,if j = 0 then v else 0) else (color W u,weight W u)

theorem read_bound {P W : ℕ} (hp : 0 < P) (v : ℤ) (j : ℕ) :
    (read P W v j).1 < P := by
  by_cases h : P = 1
  · simp [h,read]
  simp only [read,h,↓reduceIte]
  exact color_lt (Nat.mod_lt _ (base_pos hp W))

namespace Packet
variable {n K : ℕ} (A : Packet n) (l : List (Fin n))
def fetch (j : ℕ) := read A.P A.W (A.word l) j
def pair (i : Fin n) := (A.ink i,A.coeff i)

theorem fetch_one (h : A.P = 1) (j : ℕ) :
    A.fetch l j = (0,if j = 0 then (l.map A.coeff).sum else 0) := by
  simp [fetch,read,h,word]

theorem fetch_many (h : A.P ≠ 1) (j : ℕ) :
    A.fetch l j = (l[j]?.map A.pair).getD (0,0) := by
  simp only [fetch,read,word,h,↓reduceIte,Int.toNat_natCast,at_index A.bounded]
  cases l[j]? with
  | none => simp [color,weight]
  | some i =>
    obtain ⟨ha,hb,_⟩ := split (A.ink i) (A.bound i)
    simp [pair,item,ha,hb]

theorem ink_zero (h : A.P = 1) (i : Fin n) : A.ink i = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((A.shade i).trans_eq h))

theorem hit (hk : 0 < K) (hl : A.P ≠ 1 → l.length ≤ K) (i : Fin n) (hi : i ∈ l) :
    ∃ j < K, (A.fetch l j).1 = A.ink i := by
  by_cases h : A.P = 1
  · exact ⟨0,hk,by rw [A.fetch_one l h,A.ink_zero h]⟩
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hi
  exact ⟨j,hj.trans_le (hl h),by
    rw [A.fetch_many l h,List.getElem?_eq_getElem hj,eq];rfl⟩

theorem functional (hk : 0 < K) (hl : A.P ≠ 1 → l.length ≤ K) (f : ℕ → ℤ) :
    ∑ j ∈ range K, (A.fetch l j).2 * f (A.fetch l j).1 =
      (l.map fun i => A.coeff i*f (A.ink i)).sum := by
  by_cases h : A.P = 1
  · simp only [A.fetch_one l h,A.ink_zero h,ite_mul,zero_mul]
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr hk)]
    clear hl
    induction l with
    | nil => simp
    | cons i l ih => simp [add_mul,ih]
  apply range_sum _ _ _ _ (hl h)
  intro j
  rw [A.fetch_many l h]
  cases l[j]? <;> simp [pair]

end Packet
end BOne.Pockets
