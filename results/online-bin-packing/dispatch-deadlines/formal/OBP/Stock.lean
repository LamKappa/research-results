import OBP.Model

/-! Offline completion on the exact size grid. The partitions below use the
actual item multisets throughout, including the final point-window items. -/
noncomputable section
namespace OBP

open Multiset

private theorem split_card {s : Bin} {k : ℕ} (hk : k ≤ s.card) :
    ∃ a b : Bin, s = a + b ∧ a.card = k := by
  induction k generalizing s with
  | zero => exact ⟨0, s, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
    obtain ⟨r, rfl⟩ := exists_cons_of_mem hx
    rw [card_cons] at hk
    obtain ⟨a,b,rfl,ha⟩ := ih (s := r) (by omega)
    exact ⟨x ::ₘ a, b, by simp, by simp [ha]⟩

theorem tiny_vol {q : ℝ} {s : Bin} (hs : ∀ x ∈ s, x.s = q) :
    vol s = (s.card : ℝ) * q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    obtain ⟨hx, hs⟩ := forall_mem_cons.mp hs
    rw [vol_cons, hx, ih hs, card_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem tiny_split {q : ℝ} {s : Bin} (hs : ∀ x ∈ s, x.s = q) (hq : 0 < q)
    {k : ℕ} (hk : (k : ℝ)*q ≤ vol s) :
    ∃ a b : Bin, s = a + b ∧ vol a = (k : ℝ)*q := by
  rw [tiny_vol hs] at hk
  have h : k ≤ s.card := by exact_mod_cast (le_of_mul_le_mul_right hk hq)
  obtain ⟨a,b,rfl,ha⟩ := split_card h
  refine ⟨a,b,rfl,?_⟩
  rw [tiny_vol (q := q) (fun x hx => hs x (mem_add.mpr (.inl hx))), ha]

theorem tiny_pack {q t : ℝ} {s : Bin} {M : ℕ} (hs : ∀ x ∈ s, x.s = q)
    (hq : 0 < q) (hgrid : ∃ k : ℕ, (1:ℝ) = k*q)
    (hvol : vol s = M) (hc : Covers s t) : Pack M s := by
  obtain ⟨k, hk⟩ := hgrid
  induction M generalizing s with
  | zero =>
    rw [tiny_vol hs, Nat.cast_zero] at hvol
    have hz := (mul_eq_zero.mp hvol).resolve_right hq.ne'
    have he : s.card = 0 := by exact_mod_cast hz
    rw [card_eq_zero.mp he]
    exact .nil
  | succ n ih =>
    rw [Nat.cast_succ] at hvol
    obtain ⟨a,b,rfl,ha⟩ := tiny_split hs hq (k := k) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
    rw [vol_add, ha] at hvol
    refine .add ⟨by linarith, t, fun x hx => hc x (mem_add.mpr (.inl hx))⟩ ?_
    exact ih (fun x hx => hs x (mem_add.mpr (.inr hx))) (by linarith)
      (fun x hx => hc x (mem_add.mpr (.inr hx)))

private theorem grid_sub {q : ℝ} (hq : 0 < q) {u v : ℝ}
    (hu : ∃ i : ℕ, u = i*q) (hv : ∃ j : ℕ, v = j*q) (h : v ≤ u) :
    ∃ k : ℕ, u-v = k*q := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  have hji : j ≤ i := by exact_mod_cast (le_of_mul_le_mul_right h hq)
  exact ⟨i-j, by rw [Nat.cast_sub hji, sub_mul]⟩

private theorem grid_add {q u v : ℝ}
    (hu : ∃ i : ℕ, u = i*q) (hv : ∃ j : ℕ, v = j*q) :
    ∃ k : ℕ, u+v = k*q := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  exact ⟨i+j, by rw [Nat.cast_add, add_mul]⟩

/-- A partition into bins with reserved capacity for one final arrival each. -/
private inductive Reserve (c : ℝ) : ℕ → Bin → Prop
  | nil : Reserve c 0 0
  | add {n : ℕ} {s b : Bin} : vol b ≤ c → Reserve c n s → Reserve c (n+1) (b+s)

private def Efficient (c : ℝ) (s : Bin) : Prop :=
  ∃ R : ℕ, (R : ℝ)*c < vol s + c ∧ Reserve c R s

private theorem append_full {c : ℝ} {s b : Bin} (hb : vol b = c)
    (hs : Efficient c s) : Efficient c (b+s) := by
  obtain ⟨R,hR,h⟩ := hs
  refine ⟨R+1, ?_, .add hb.le h⟩
  rw [vol_add, hb, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  linarith

private theorem reserve_tiny {q c : ℝ} {s : Bin} (hq : 0 < q) (hc : 0 < c)
    (hgrid : ∃ k : ℕ, c = k*q) (hs : ∀ x ∈ s, x.s = q) :
    Efficient c s := by
  obtain ⟨k,hk⟩ := hgrid
  suffices ∀ n, s.card ≤ n → Efficient c s from this s.card le_rfl
  intro n
  induction n generalizing s with
  | zero =>
    intro h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
    exact ⟨0, by simpa using hc, .nil⟩
  | succ n ih =>
    intro h
    by_cases he : s = 0
    · rw [he]
      exact ⟨0, by simpa using hc, .nil⟩
    by_cases hsmall : vol s ≤ c
    · have hpos : 0 < vol s := by
        rw [tiny_vol hs]
        exact mul_pos (by exact_mod_cast card_pos.mpr he) hq
      exact ⟨1, by simpa using hpos, by simpa using Reserve.add hsmall (.nil)⟩
    obtain ⟨a,b,rfl,ha⟩ := tiny_split hs hq (k := k) (by linarith)
    have ha' : a ≠ 0 := by
      intro he'
      rw [he', vol_zero] at ha
      linarith
    rw [card_add] at h
    have hcard := card_pos.mpr ha'
    exact append_full (ha.trans hk.symm) <|
      ih (fun x hx => hs x (mem_add.mpr (.inr hx))) (by omega)

private theorem finish_reserve {q l u : ℝ} {s : Bin} {R : ℕ}
    (hr : Reserve (1-q) R s)
    (hc : ∀ x ∈ s, x.a ≤ l ∧ u ≤ x.d)
    (p : Bin) (hp : p.card = R)
    (hw : ∀ x ∈ p, l ≤ x.a ∧ x.a ≤ u ∧ x.a = x.d ∧ x.s = q) :
    Pack R (s+p) := by
  induction hr generalizing p with
  | nil =>
    rw [card_eq_zero.mp hp, zero_add]
    exact .nil
  | @add n s b hb _ ih =>
    obtain ⟨x, hx⟩ := card_pos_iff_exists_mem.mp (show 0 < p.card by omega)
    obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
    rw [card_cons] at hp
    obtain ⟨⟨hl,hu,hd,hs⟩,hw'⟩ := forall_mem_cons.mp hw
    have hf : Fits (x ::ₘ b) := by
      refine ⟨by rw [vol_cons,hs]; linarith, x.a, ?_⟩
      intro y hy
      rcases mem_cons.mp hy with rfl | hy
      · exact ⟨le_rfl,hd.le⟩
      obtain ⟨h₁,h₂⟩ := hc y (mem_add.mpr (.inl hy))
      exact ⟨h₁.trans hl, hu.trans h₂⟩
    rw [add_cons, Multiset.add_assoc, ← cons_add]
    exact .add hf (ih (fun x hx => hc x (mem_add.mpr (.inr hx))) r (by omega) hw')

private theorem medium_grid {q : ℝ} {N : ℕ} (hN : (1:ℝ)/3 = N*q) {x : Item}
    (hx : x.s = 1/3 ∨ x.s = 1/3+6*q) :
    1/3 ≤ x.s ∧ x.s ≤ 1/3+6*q ∧ (∃ k : ℕ, x.s = k*q) := by
  have hq : 0 ≤ q := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N) h.le
    linarith
  rcases hx with e | e
  · exact ⟨e.ge, by linarith, N, e.trans hN⟩
  · exact ⟨by linarith, e.le, N+6, by push_cast; rw [add_mul, ← hN]; exact e⟩

/-- Pair two medium items whenever possible. An odd last one uses the
additional unit of slack, and no further medium-item reserve is required. -/
private theorem reserve_stock {q : ℝ} {s m : Bin} {N : ℕ}
    (hq : 0 < q) (hN : (1:ℝ)/3 = N*q) (h13 : 13*q ≤ 1/3)
    (hs : ∀ x ∈ s, x.s = q) (hm : ∀ x ∈ m, x.s = 1/3 ∨ x.s = 1/3+6*q)
    (hF : (m.card:ℝ)/6+1 ≤ vol s) : Efficient (1-q) (s+m) := by
  have hpos : 0 < 1-q := by linarith
  have hgrid : ∃ k : ℕ, 1-q = k*q := by
    refine grid_sub hq ⟨3*N, ?_⟩ ⟨1,by simp⟩ (by linarith)
    rw [Nat.cast_mul, mul_assoc, ← hN]
    norm_num
  suffices ∀ n, m.card ≤ n → Efficient (1-q) (s+m) from this m.card le_rfl
  intro n
  induction n generalizing s m with
  | zero =>
    intro h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h), Multiset.add_zero]
    exact reserve_tiny hq hpos hgrid hs
  | succ n ih =>
    intro h
    by_cases he : m = 0
    · rw [he, Multiset.add_zero]
      exact reserve_tiny hq hpos hgrid hs
    obtain ⟨x,hx⟩ := exists_mem_of_ne_zero he
    obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
    obtain ⟨hx',hr⟩ := forall_mem_cons.mp hm
    obtain ⟨hxl,hxu,hxg⟩ := medium_grid hN hx'
    by_cases hr0 : r = 0
    · subst r
      obtain ⟨k,hk⟩ := grid_sub hq hgrid hxg (by linarith)
      simp only [card_cons, card_zero, Nat.cast_add, Nat.cast_zero, Nat.cast_one] at hF
      obtain ⟨a,b,rfl,ha⟩ := tiny_split hs hq (k := k) (by linarith)
      rw [add_cons, Multiset.add_zero, ← cons_add]
      exact append_full (by rw [vol_cons,ha]; linarith)
        (reserve_tiny hq hpos hgrid (fun y hy => hs y (mem_add.mpr (.inr hy))))
    obtain ⟨y,hy⟩ := exists_mem_of_ne_zero hr0
    obtain ⟨m',rfl⟩ := exists_cons_of_mem hy
    obtain ⟨hy',hm'⟩ := forall_mem_cons.mp hr
    obtain ⟨hyl,hyu,hyg⟩ := medium_grid hN hy'
    obtain ⟨k,hk⟩ := grid_sub hq hgrid (grid_add hxg hyg) (by linarith)
    rw [card_cons,card_cons] at h hF
    push_cast at hF
    have hnonneg : 0 ≤ (m'.card : ℝ) := Nat.cast_nonneg _
    obtain ⟨a,b,rfl,ha⟩ := tiny_split hs hq (k := k) (by linarith)
    rw [vol_add,ha] at hF
    have hb : (m'.card:ℝ)/6+1 ≤ vol b := by linarith
    rw [add_cons,add_cons,Multiset.add_assoc, ← cons_add, ← cons_add]
    exact append_full (by rw [vol_cons,vol_cons,ha]; linarith)
      (ih (fun z hz => hs z (mem_add.mpr (.inr hz))) hm' hb (by omega))

/-- The number of reserved bins is fixed before the point sequence is chosen. -/
theorem stock_pack {q l u : ℝ} {s m : Bin} {N : ℕ}
    (hq : 0 < q) (hN : (1:ℝ)/3 = N*q) (h13 : 13*q ≤ 1/3)
    (hs : ∀ x ∈ s, x.s = q) (hm : ∀ x ∈ m, x.s = 1/3 ∨ x.s = 1/3+6*q)
    (hF : (m.card:ℝ)/6+1 ≤ vol s)
    (hc : ∀ x ∈ s+m, x.a ≤ l ∧ u ≤ x.d) :
    ∃ R : ℕ, (R:ℝ)*(1-q) < vol (s+m)+(1-q) ∧
      ∀ p : Bin, p.card = R → (∀ x ∈ p, l ≤ x.a ∧ x.a ≤ u ∧ x.a = x.d ∧ x.s = q) →
        Pack R (s+m+p) := by
  obtain ⟨R,hR,h⟩ := reserve_stock hq hN h13 hs hm hF
  exact ⟨R,hR,finish_reserve h hc⟩
end OBP
