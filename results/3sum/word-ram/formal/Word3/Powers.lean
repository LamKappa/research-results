import Word3.Schedule

/-! Uniform finite charges before the final constant and logarithm
allowance. The rates count both the rounded field coordinates and the
number of two-interval origins. -/
namespace Word3.Scale
variable {p m a n κ v : ℕ}

abbrev high (p m a v : ℕ) := prefixRows p m * (a*v)
abbrev band (p m a v : ℕ) := bandRows p m * (a*v)
abbrev tail (p m a v : ℕ) := tailRows p m * (a*v)
abbrev straight (p m a v : ℕ) := len p m S * (a*v)
abbrev bits (p m a v : ℕ) := straight p m a v * Nat.log 2 p

theorem Settings.axes (h : Settings κ p m a) (v : ℕ) :
    high p m a v ≤ 3*(m*(a*v)) ∧ band p m a v ≤ 2*(m*(a*v)) ∧
    tail p m a v ≤ m*(a*v) ∧ straight p m a v ≤ m*(a*v) := by
  have hS := h.axis (by decide : S ≤ precision)
  have hH := h.axis (by decide : Head ≤ precision)
  have hE := h.axis (by decide : End ≤ precision)
  have hT := h.axis (by decide : Tag ≤ precision)
  have hR := h.axis (by decide : Rest ≤ precision)
  have hY := h.axis (by decide : Y ≤ precision)
  unfold high band tail straight prefixRows bandRows tailRows
  rw [← Nat.mul_assoc 3 m, ← Nat.mul_assoc 2 m]
  exact ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega),
    Nat.mul_le_mul_right _ hY,Nat.mul_le_mul_right _ hS⟩

theorem Settings.eights (h : Settings κ p m a) (v : ℕ) :
    8^(high p m a v+(band p m a v + tail p m a v)) ≤ root m a v ^ 18 := by
  obtain ⟨s,f,g,_⟩ := h.axes v
  rw [show (8:ℕ)=2^3 by decide,←pow_mul,root_eq,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Settings.systems (h : Settings κ p m a) (v : ℕ) :
    2^straight p m a v ≤ root m a v ∧
    2^tail p m a v ≤ root m a v ∧ 2^band p m a v ≤ root m a v^2 := by
  obtain ⟨_,f,g,j⟩ := h.axes v
  rw [root_eq, ←pow_mul]
  exact ⟨Nat.pow_le_pow_right (by decide) j,Nat.pow_le_pow_right (by decide) g,
    Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem Settings.volume_bits (h : Settings κ p m a) (v : ℕ) :
    root m a v ^ (S-1) ≤ 2^bits p m a v ∧ 2^bits p m a v ≤ root m a v ^ (S+1) := by
  have hp := h.psize
  have w : Sized p (straight p m a v) (root m a v) S := Word3.Scale.axis h.block S a v
  have h1 : p ≤ 2^(Nat.log 2 p + 1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  have h2 := Nat.pow_log_le_self 2 (show p ≠ 0 by omega)
  have zpos : 0 < root m a v := Nat.pow_pos (Nat.pow_pos (by decide))
  constructor
  · apply Nat.le_of_mul_le_mul_right _ zpos
    have hh := w.1.trans (Nat.pow_le_pow_left h1 _)
    rw [←pow_mul,Nat.add_mul,Nat.one_mul,pow_add,
      Nat.mul_comm (Nat.log 2 p)] at hh
    rw [←pow_succ,Nat.sub_add_cancel (by decide : 1 ≤ S)]
    exact hh.trans (Nat.mul_le_mul_left _ (h.systems v).1)
  · unfold bits
    rw [Nat.mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left h2 _).trans w.2

theorem joint_volume (cfg : Settings κ p m a) (v : ℕ) :
    root m a v ^ 15168000 ≤ p^(high p m a v+band p m a v) ∧
    root m a v ^ 21395200 ≤ p^(high p m a v+(band p m a v+tail p m a v)) := by
  obtain ⟨s,_,g,_,r,_⟩ := pref_band cfg.block a v
  rw [pow_add p,pow_add p (high p m a v),pow_add p]
  constructor
  · rw [show (15168000:ℕ)=H+D by decide,pow_add (root m a v)]
    exact Nat.mul_le_mul s g
  · rw [show (21395200:ℕ)=H+(D+Y) by decide,pow_add (root m a v),pow_add (root m a v)]
    exact Nat.mul_le_mul s (Nat.mul_le_mul g r)

end Word3.Scale
