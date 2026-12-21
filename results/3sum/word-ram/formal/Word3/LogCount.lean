import Word3.QuickLength

/-! Logarithmically many digits over any fixed alphabet fit in a
short word. Their exponent is reflected in the required word size. -/
set_option autoImplicit false
namespace Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y}
  {N f g : X → ℕ} {b : ℕ}

def LogCount (N f : X → ℕ) := ∃ k, ∀ x, f x ≤ k * bits (N x)

theorem LogCount.of_le (h : LogCount N f) (k : ∀ x, g x ≤ f x) : LogCount N g := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,fun x => (k x).trans (h x)⟩

theorem LogCount.constant (N : X → ℕ) (a : ℕ) : LogCount N (fun _ => a) :=
  ⟨a,fun _ => Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (bits_two _))⟩

theorem LogCount.left (h : LogCount N f) (k : ℕ) : LogCount N (fun x => k * f x) := by
  obtain ⟨d,h⟩ := h
  exact ⟨k*d,fun x => (Nat.mul_le_mul_left k (h x)).trans_eq (mul_assoc ..).symm⟩

theorem LogCount.right (h : LogCount N f) (k : ℕ) : LogCount N (fun x => f x * k) :=
  (h.left k).of_le fun _ => (Nat.mul_comm ..).le

theorem LogCount.add (hf : LogCount N f) (hg : LogCount N g) :
    LogCount N (fun x => f x + g x) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,k⟩ := hg
  exact ⟨a+b,fun x => (Nat.add_le_add (h x) (k x)).trans_eq (Nat.add_mul ..).symm⟩

theorem LogCount.tiny (h : LogCount N f) : Tiny N f := by
  obtain ⟨d,h⟩ := h
  have t : Tiny N (fun x => bits (N x)) := ⟨1,by simp⟩
  exact ((Tiny.const N d).mul t).of_le h

theorem LogCount.pow (h : LogCount N f) (b : ℕ) :
    Bound N (fun x => b^(f x)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨3*(b*k),fun x => ?_⟩
  have ht : 2^(bits (N x)) ≤ (N x+2)^3 := by
    rw [bits,pow_add,show (3:ℕ)=1+2 by decide,pow_add _ 1,pow_one]
    exact Nat.mul_le_mul ((Nat.le_log2 (by omega : N x+2 ≠ 0)).mp le_rfl)
      (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (2^b)^f x := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ 2^(b*(k*bits (N x))) := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b (hk x))
    _ = (2^bits (N x))^(b*k) := by rw [←pow_mul,mul_comm (bits _),mul_assoc]
    _ ≤ _ := (Nat.pow_le_pow_left ht _).trans_eq (pow_mul _ _ _).symm

theorem Bound.logCount (h : Bound N f) (hb : 2 ≤ b) :
    LogCount N (fun x => Length.size b (f x)) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+1,fun x => ?_⟩
  rw [Nat.mul_comm]
  exact (Length.width hb _).trans (bits_poly (h x))

theorem Bound.log (h : Bound N f) (hb : 2 ≤ b) :
    LogCount N (fun x => Nat.log b (f x)) := by
  apply (h.logCount hb).of_le
  intro x;by_cases e : f x = 0 <;> simp [Length.size,e]

theorem Bound.clog (h : Bound N f) (hb : 2 ≤ b) :
    LogCount N (fun x => Nat.clog b (f x)) :=
  ((h.of_le (fun x => Nat.sub_le (f x) 1)).logCount hb).of_le
    fun x => (Length.upper hb (f x)).le

theorem Embeds.length {π : Y → X} (i : Embeds E C π) (h : LogCount C.n f) :
    LogCount E.n (fun y => f (π y)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun y => by rw [i.n];exact hk _⟩

theorem NatFast.fixedPower (n : NatFast C f) (h : LogCount C.n f) (b : ℕ) :
    NatFast C (fun x => b^f x) :=
  (NatFast.const C b).power n h.tiny (h.pow b)

theorem NatFast.fixedDigit (n : NatFast C f) (i : NatFast C g)
    (h : LogCount C.n g) (b : ℕ) (hb : 0 < b) : NatFast C (fun x => f x / b^g x % b) :=
  n.digit b hb i h.tiny (h.pow b)

end Word3.Ram
