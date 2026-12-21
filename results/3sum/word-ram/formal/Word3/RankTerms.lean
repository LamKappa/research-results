import Word3.RankFrames
import Word3.RankPacking

/-! Compile only the nonzero determinant terms for fixed p and k. These
finite lists do not depend on n, d, or the contents of the histograms. -/

namespace Word3.Rank.Terms
open Finset
variable {Y : Type} {p k : ℕ}

def tuples (ys : List Y) : (k : ℕ) → List (Fin k → Y)
  | 0 => [Fin.elim0]
  | k+1 => ys.flatMap fun y => (tuples ys k).map fun t => (Fin.cons y t : Fin (k+1) → Y)

theorem tuple_length (ys : List Y) (k : ℕ) : (tuples ys k).length = ys.length^k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih => simp [tuples,List.length_flatMap,ih,List.sum_replicate,pow_succ']

theorem tuple_mem {ys : List Y} (h : ∀ y, y ∈ ys) (t : Fin k → Y) : t ∈ tuples ys k := by
  induction k with
  | zero =>
    simp only [tuples,List.mem_singleton]
    exact funext fun i => i.elim0
  | succ k ih =>
    rw [tuples,List.mem_flatMap]
    exact ⟨t 0,h _,List.mem_map.mpr ⟨Fin.tail t,ih _,Fin.cons_self_tail t⟩⟩

structure Enum (Y : Type) [Fintype Y] where
  list : List Y
  all : ∀ y, y ∈ list
  size : list.length = Fintype.card Y

def digitEnum (p k : ℕ) [Fact p.Prime] : Enum (Dig p k) where
  list := allWords p k
  all := mem_allWords
  size := by rw [allWords_length,source_type_count]

def pairEnum (p k : ℕ) [Fact p.Prime] : Enum (PairType p k) where
  list := (allWords p (k+k)) ×ˢ (allWords p (k+k))
  all := fun y => List.mem_product.mpr ⟨mem_allWords _,mem_allWords _⟩
  size := by rw [List.length_product,allWords_length,pair_type_count]

variable [Fintype Y] [DecidableEq Y] (E : Enum Y)

theorem all_tuples (k : ℕ) : (tuples E.list k).toFinset = univ := by
  ext t
  simp only [List.mem_toFinset,tuple_mem E.all,mem_univ]

theorem tuple_nodup (k : ℕ) : (tuples E.list k).Nodup := by
  have he : (tuples E.list k).toFinset.card = (tuples E.list k).length := by
    rw [all_tuples,card_univ,Fintype.card_fun,Fintype.card_fin,tuple_length,E.size]
  exact (Multiset.toFinset_card_eq_card_iff_nodup
    (m := (tuples E.list k : Multiset (Fin k → Y)))).mp he

def chosen (pay : (Fin k → Y) → ℕ) := (tuples E.list k).filter fun t => decide (pay t ≠ 0)

def value (count : Y → ℕ) (l : List (Fin k → Y)) : ℕ :=
  (l.map fun t => ∏ i, count (t i)).sum

omit [DecidableEq Y] in
theorem chosen_le (pay : (Fin k → Y) → ℕ) :
    (chosen E pay).length ≤ (Fintype.card Y)^k :=
  (List.length_filter_le _ _).trans (by rw [tuple_length,E.size])

theorem value_eq (count : Y → ℕ) (pay : (Fin k → Y) → ℕ)
    (hpay : ∀ t, pay t ≤ 1) : value count (chosen E pay) = fromHistogram count pay := by
  have h : (chosen E pay).toFinset = univ.filter (fun t => pay t ≠ 0) := by
    ext t
    simp [chosen,tuple_mem E.all]
  have hnd : (chosen E pay).Nodup := (tuple_nodup E k).filter _
  rw [value,← List.sum_toFinset _ hnd,h,sum_filter,fromHistogram]
  apply sum_congr rfl
  intro t _
  by_cases hp : pay t = 0
  · simp [hp]
  · have : pay t = 1 := by have := hpay t;omega
    simp [this]

omit [Fintype Y] [DecidableEq Y] in
theorem value_le (count : Y → ℕ) {H : ℕ} (h : ∀ y, count y ≤ H) (l : List (Fin k → Y)) :
    value count l ≤ l.length * H^k := by
  unfold value
  apply le_trans (List.sum_le_length_nsmul _ (H^k) ?_)
  · simp
  intro x hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  exact (prod_le_prod fun _ _ => h _).trans (by simp)

end Word3.Rank.Terms
