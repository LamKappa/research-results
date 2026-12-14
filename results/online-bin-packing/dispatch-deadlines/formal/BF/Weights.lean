import BF.Statement
import EF.Minima

/-! Ten units per bin, with a capped linear bonus. -/
noncomputable section
namespace OBP.BF
open EF.Batch Multiset

def bonus (s : ℝ) : ℝ := min 1 (max 0 (6*s-1))
def price (s : ℝ) : ℝ := if s ≤ 1/2 then 12*s + bonus s else 10
def mass (b : Bag) := (b.map price).sum
def extra (b : Bag) := (b.map bonus).sum
def Positive (b : Bag) := ∀ y ∈ b, 0 < y

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]
@[simp] theorem mass_cons (x) (b) : mass (x ::ₘ b) = price x + mass b := by simp [mass]
@[simp] theorem mass_add (a b) : mass (a+b) = mass a + mass b := by simp [mass]
@[simp] theorem extra_cons (x) (b) : extra (x ::ₘ b) = bonus x + extra b := by simp [extra]

variable {b : Bag} {x y m : ℝ}

theorem bonus_nn (s) : 0 ≤ bonus s := le_min zero_le_one (le_max_left _ _)
theorem price_nn (h : 0 < x) : 0 ≤ price x := by
  unfold price; split
  · linarith [bonus_nn x]
  norm_num

theorem mass_nn (hp : Positive b) : 0 ≤ mass b := by
  apply Multiset.sum_nonneg
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact price_nn (hp x hx)

theorem item (hp : Positive b) (hx : x ∈ b) : price x ≤ mass b := by
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
  rw [mass_cons]
  exact le_add_of_nonneg_right (mass_nn (forall_mem_cons.mp hp).2)

theorem mass_mono {a : Bag} (hp : Positive b) (h : a ≤ b) : mass a ≤ mass b := by
  obtain ⟨r,rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [mass_add]
  exact le_add_of_nonneg_right (mass_nn (fun x hx => hp x (mem_add.mpr (.inr hx))))

theorem small_formula (h : ∀ s ∈ b, s ≤ 1/2) : mass b = 12*b.sum + extra b := by
  induction b using Multiset.induction_on with
  | empty => simp [extra]
  | cons s b ih =>
    obtain ⟨hs,h⟩ := forall_mem_cons.mp h
    rw [mass_cons,extra_cons,price,ite_eq_left hs,sum_cons,ih h]; ring

theorem modest (hp : Positive b) (h : mass b < 10) : ∀ y ∈ b, y ≤ 1/2 := by
  intro z hz
  by_contra hn
  have le := item hp hz
  rw [price,ite_eq_right hn] at le
  linarith

theorem low_bonus (hx : 0 < x) : bonus x ≤ 3*x := by
  unfold bonus
  rcases le_total x (1/3) with h|h
  · exact min_le_of_right_le (max_le (by linarith) (by linarith))
  exact min_le_of_left_le (by linarith)

theorem small_mass (hp : Positive b) (h : ∀ s ∈ b, s ≤ 1/2) :
    mass b ≤ 15*b.sum := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons x b ih =>
    obtain ⟨hx,h⟩ := forall_mem_cons.mp h
    obtain ⟨px,hp⟩ := forall_mem_cons.mp hp
    rw [mass_cons,price,ite_eq_left hx,sum_cons]
    linarith [ih hp h,low_bonus px]

theorem positive_bonus (hp : Positive b) (h : 0 < extra b) : extra b ≤ 6*b.sum-1 := by
  induction b using Multiset.induction_on with
  | empty => simp [extra] at h
  | cons x b ih =>
    obtain ⟨px,hp⟩ := forall_mem_cons.mp hp
    have sb : 0 ≤ b.sum := sum_nonneg (fun s hs => (hp s hs).le)
    rw [extra_cons] at h ⊢
    rw [sum_cons]
    by_cases h1 : 0 < extra b
    · have hh := ih hp h1
      have hx : bonus x ≤ 6*x := min_le_of_right_le (max_le (by linarith) (by linarith))
      linarith
    have hx : 0 < bonus x := by linarith
    have pos : 0 < 6*x-1 :=
      (lt_max_iff.mp ((lt_min_iff.mp hx).2)).resolve_left (lt_irrefl _)
    have hh : bonus x ≤ 6*x-1 := by
      unfold bonus; rw [max_eq_right pos.le]; exact min_le_right _ _
    linarith

theorem half_bonus (hp : Positive b) (h : b.sum ≤ 1/2) : extra b ≤ 1 := by
  induction b using Multiset.induction_on with
  | empty => simp [extra]
  | cons x b ih =>
    obtain ⟨px,hp⟩ := forall_mem_cons.mp hp
    rw [extra_cons]
    rw [sum_cons] at h
    by_cases he : 0 < extra b
    · have tail := positive_bonus hp he
      have hx : 0 < 6*x-1 → bonus x ≤ 6*x-1 := fun hh => by
        unfold bonus; rw [max_eq_right hh.le]; exact min_le_right _ _
      by_cases hg : 0 < 6*x-1
      · linarith [hx hg]
      have hzero : bonus x ≤ 0 := min_le_of_right_le (max_le le_rfl (le_of_not_gt hg))
      linarith [ih hp (by linarith)]
    have le : bonus x ≤ 1 := min_le_left _ _
    linarith

theorem offline (hp : Positive b) (hc : b.sum ≤ 1) : mass b ≤ 17 := by
  by_cases h : ∀ y ∈ b, y ≤ 1/2
  · linarith [small_mass hp h]
  push Not at h
  obtain ⟨x,hx,big⟩ := h
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
  obtain ⟨_,pr⟩ := forall_mem_cons.mp hp
  rw [sum_cons] at hc
  have half : r.sum ≤ 1/2 := by linarith
  have size : ∀ y ∈ r, y ≤ 1/2 := fun y hy =>
    (Multiset.single_le_sum (fun z hz => (pr z hz).le) y hy).trans half
  rw [mass_cons,price,ite_eq_right big.not_ge,small_formula size]
  linarith [half_bonus pr half]

/-- Strict overload by an additional copy of any lower bound on the sizes
already forces weight ten. This includes singletons. -/
theorem heavy (hp : Positive b) (hn : b ≠ 0) (hm : ∀ y ∈ b, m ≤ y)
    (over : 1 < b.sum + m) : 10 ≤ mass b := by
  by_contra! hs
  have hh := modest hp hs
  obtain ⟨x,hx⟩ := exists_mem_of_ne_zero hn
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
  obtain ⟨mx,mm⟩ := forall_mem_cons.mp hm
  obtain ⟨lx,ll⟩ := forall_mem_cons.mp hh
  by_cases e : r = 0
  · rw [e,sum_cons,sum_zero] at over
    linarith
  obtain ⟨y,hy⟩ := exists_mem_of_ne_zero e
  obtain ⟨s,rfl⟩ := exists_cons_of_mem hy
  obtain ⟨my,_⟩ := forall_mem_cons.mp mm
  obtain ⟨ly,ls⟩ := forall_mem_cons.mp ll
  obtain ⟨_,ps⟩ := forall_mem_cons.mp (forall_mem_cons.mp hp).2
  rw [mass_cons,mass_cons,price,price,ite_eq_left lx,ite_eq_left ly] at hs
  rw [sum_cons,sum_cons] at over
  by_cases med : m ≤ 1/3
  · have bx : 6*m-1 ≤ bonus x := le_min (by linarith) (le_max_of_le_right (by linarith))
    have by' : 6*m-1 ≤ bonus y := le_min (by linarith) (le_max_of_le_right (by linarith))
    rw [small_formula ls] at hs
    have nn : 0 ≤ extra s := by
      apply Multiset.sum_nonneg
      intro z hz; obtain ⟨w,_,rfl⟩ := mem_map.mp hz; exact bonus_nn w
    linarith
  have bx : 1 ≤ bonus x := le_min le_rfl (le_max_of_le_right (by linarith))
  have by' : 1 ≤ bonus y := le_min le_rfl (le_max_of_le_right (by linarith))
  linarith [mass_nn ps]

end OBP.BF
