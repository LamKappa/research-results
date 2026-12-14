import ST.Translate
/-! Lift the finite comparison to a collection of arbitrarily many price
observations. The depth map may have repeated values and absent levels. -/
namespace ST.Local
open Kernel

def slotCount (h : ℕ) := if h = 1 then 2 else 4

structure Input (E : Type) where
  rows : Finset E
  depth : E → ℕ
  slot : E → ℕ
  price : E → ℝ
  positive : ∀ e ∈ rows, 1 ≤ depth e
  valid : ∀ e ∈ rows, slot e < slotCount (depth e)
  free : ∀ e ∈ rows, 0 ≤ price e

def encode (h s : ℕ) := if h = 1 then s else 2 + 4 * (h-2) + s

theorem encode_spec {h s : ℕ} (lo : 1 ≤ h) (hi : h ≤ 12) (v : s < slotCount h) :
    encode h s < 46 ∧ depth (encode h s) = h ∧ slot (encode h s) = s := by
  unfold encode depth slot slotCount at *
  by_cases he : h = 1 <;> simp [he] at v ⊢ <;> (try split_ifs) <;> omega

variable {E : Type}
noncomputable def Input.eval (p : Input E) (q : ℕ → ℕ → ℚ) : ℝ :=
  ∑ e ∈ p.rows, (q (p.depth e) (p.slot e) : ℝ) * p.price e

def Input.key (p : Input E) (e : E) := encode (p.depth e) (p.slot e)

noncomputable def Input.vector (p : Input E) (a b : ℝ) (i : ℕ) :=
  (∑ e ∈ p.rows, if i = p.key e then p.price e else 0) +
    (if i = 46 then a else 0) + (if i = 47 then b else 0)

def Input.Short (p : Input E) := ∀ e ∈ p.rows, p.depth e ≤ 12

theorem Input.nn (p : Input E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ℕ) :
    0 ≤ p.vector a b i := by
  unfold vector
  apply add_nonneg _ (by split <;> first | assumption | exact le_rfl)
  apply add_nonneg _ (by split <;> first | assumption | exact le_rfl)
  exact Finset.sum_nonneg fun e he => by split; exact p.free e he;exact le_rfl

theorem Input.vector_sum (p : Input E) (hp : p.Short) (a b : ℝ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range 48, f i * p.vector a b i) =
      (∑ e ∈ p.rows, f (p.key e) * p.price e) + f 46*a + f 47*b := by
  simp only [vector,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_range, show 46 < 48 by decide,
    show 47 < 48 by decide,ite_true]
  have : ∀ e ∈ p.rows, p.key e < 48 :=
    fun e he => (encode_spec (p.positive e he) (hp e he) (p.valid e he)).1.trans (by decide)
  congr 2
  exact Finset.sum_congr rfl fun e he => ite_eq_left (this e he)

theorem Input.key_spec (p : Input E) (hp : p.Short) (e) (he : e ∈ p.rows) :
    p.key e < 46 ∧ Local.depth (p.key e) = p.depth e ∧ Local.slot (p.key e) = p.slot e :=
  encode_spec (p.positive e he) (hp e he) (p.valid e he)

theorem Input.line_eq (p : Input E) (hp : p.Short) (a b : ℝ) (r : ℕ) :
    line (p.vector a b) r = p.eval (coef r) +
      (if r<12 ∨ 31≤r ∧ r<799 then -a else 0) +
      (if 12≤r ∧ r<24 then -b else 0) := by
  rw [line,p.vector_sum hp a b (fun i => (col r i : ℝ))]
  have eq : (∑ e ∈ p.rows, (col r (p.key e) : ℝ) * p.price e) = p.eval (coef r) := by
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨h,d,s⟩ := p.key_spec hp e he
    rw [col,ite_eq_left h,d,s]
  rw [eq]
  simp only [col,show ¬46<46 by decide,show ¬47<46 by decide,show 47≠46 by decide,
    ite_false,ite_true]
  split_ifs <;> push_cast <;> ring

theorem Input.conclude (p : Input E) (hp : p.Short) (a b : ℝ)
    (h : Conclusion packet (p.vector a b)) :
    (∑ e ∈ p.rows, (beta (p.depth e) : ℝ) * p.price e) ≤
      rate1 * a + rate3 * b := by
  have t := real_goal h
  rw [p.vector_sum hp a b (fun i => (rhs i : ℝ))] at t
  have eq : (∑ e ∈ p.rows, (rhs (p.key e) : ℝ) * p.price e) =
      ∑ e ∈ p.rows, (beta (p.depth e) : ℝ) * p.price e := by
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨h,d,_⟩ := p.key_spec hp e he
    rw [rhs,ite_eq_left h,d]
  rw [eq,show rhs 46 = -(rate1:Int) by rfl,show rhs 47 = -(rate3:Int) by rfl] at t
  push_cast at t
  linarith

/-- Gain bounds for a single price window. Choice 4 has two constraints
because the last branch of the rebate uses a maximum. -/
structure Gain (p : Input E) (a b : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  small : ∀ i < 12, p.eval (offer 1 i) ≤ a
  large : ∀ i < 12, p.eval (offer 3 i) ≤ b
  dynamic : ∀ i < 128, ∃ k < 5, p.eval (action i k) ≤ a ∧
    (k = 4 → p.eval (action i 5) ≤ a)

end ST.Local
