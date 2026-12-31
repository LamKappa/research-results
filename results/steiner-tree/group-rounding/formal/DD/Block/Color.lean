import DD.Late.Pairs
import DD.Early.Partition
import DD.Budget.Exchange

/-! The charge of a single exchange in a disjoint interval. Set M denotes
marked positions, the random set S consists of unmarked leaves. Conditioning
only fixes the clocks touching the unmarked requirements. -/
namespace DD.Block
open Finset KSum Clock Early Price Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {a b c : V}
   {t : ℝ} {B : Finset V}

def shade (A : World V ι) (B : Finset V) := A.J.filter fun i => Disjoint B (A.G i)
def rest (A : World V ι) (B : Finset V) (a : V) := mu (shade A B) A.G A.x {a}
def both (A : World V ι) (a b : V) := A.σ {a,b}
def lit (a : V) := clear {a}
def event (B : Finset V) (a b c : V) (S : Finset V) :=
  unmarked B S * (lit a S*lit b S*lit c S)

theorem event_hit (B : Finset V) (a b c : V) (S : Finset V) :
    event B a b c S = if B ⊆ S ∧ a ∉ S ∧ b ∉ S ∧ c ∉ S then 1 else 0 := by
  simp only [event,lit,clear,unmarked,disjoint_singleton_left]
  split_ifs <;> norm_num
  all_goals tauto

theorem shade_nn (A : World V ι) (B : Finset V) :
    ∀ i ∈ shade A B, 0 ≤ A.x i := fun _ hi =>
  A.rates.nonneg _ (mem_filter.mp hi).1

theorem shelf (ha : a ∈ A.U) (B : Finset V) : rest A B a ≤ 1 := by
  rw [←A.one ha,rest,shade,World.μ,mu,mu,sum_filter]
  apply sum_le_sum
  intro i hi
  split_ifs <;> first | exact le_rfl | exact A.rates.nonneg i hi

theorem triangle (ha : a ∈ A.U) (b c : V) :
    both A a b + both A a c ≤ 1 + both A b c := by
  rw [←A.one ha]
  unfold both World.σ World.μ sigma mu
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have x := A.rates.nonneg i hi
  by_cases a1 : a ∈ A.G i <;> by_cases b1 : b ∈ A.G i <;> by_cases c1 : c ∈ A.G i <;>
    simp [a1,b1,c1,x,insert_subset_iff]

theorem adding (A : World V ι) (B : Finset V) (a b : V) :
    rest A B a ≤ rest A (insert b B) a + both A a b := by
  unfold rest shade both World.σ sigma mu
  rw [sum_filter,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have x := A.rates.nonneg i hi
  by_cases a1 : a ∈ A.G i <;> by_cases b1 : b ∈ A.G i <;>
    by_cases c1 : Disjoint B (A.G i) <;> simp [a1,b1,c1,x,insert_subset_iff]

theorem nil_rest (ha : a ∈ A.U) : rest A ∅ a = 1 := by
  unfold rest shade;simp;exact A.one ha

theorem commute (A : World V ι) (a b : V) : both A a b = both A b a := by
  rw [both,both,show ({a,b}:Finset V)={b,a} by ext;simp [or_comm]]

theorem free_two (ha : a ∈ A.U) {u v : V} (b : both A a u + both A a v ≤ 4/5) :
    1/5 ≤ rest A {u,v} a := by
  have f := adding A ∅ a v
  rw [nil_rest ha,insert_empty_eq] at f
  linarith only [b,f,adding A {v} a u]

theorem free_three (ha : a ∈ A.U) {u v w : V}
    (b : both A a u + both A a v + both A a w ≤ 4/5) :
    1/5 ≤ rest A {u,v,w} a := by
  have f := adding A ∅ a w
  rw [nil_rest ha,insert_empty_eq] at f
  linarith only [b,f,adding A {w} a v,adding A {v,w} a u]

theorem lit_price (ha : a ∈ A.U) (lo : 1/5 ≤ rest A B a) (k : 0 ≤ t) :
    q t/5 ≤ avg (shade A B) A.G A.x t A.U (lit a) := by
  have eq : lit a = fun S => 1-unmarked {a} S := by
    funext S;unfold lit clear unmarked;by_cases h : a ∈ S <;> simp [h]
  rw [eq,avg_sub,avg_const,survival,ite_eq_left (singleton_subset_iff.mpr ha)]
  change _ ≤ 1 - decay (rest A B a) t
  have u := chord_decay (by linarith only [lo] : 0 ≤ rest A B a) (shelf ha _) t
  have h := mul_le_mul_of_nonneg_right lo (q_pos k)
  unfold q at h ⊢
  linarith only [h,u]
end
end DD.Block
