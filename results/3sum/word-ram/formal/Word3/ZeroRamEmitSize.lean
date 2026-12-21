import Word3.ZeroRamEmitInput

/-! Uniform size, address and time bounds for the fused packet consumer. -/

namespace Word3.Zero.Low.Emit

open Word3.Ram Packet

variable {α β : Type*} {b d j c K D A N h S L J : ℕ} {x : Digits d}

def degree (b c A D h K : ℕ) :=
  exponent (head b K) c A D h K + (process b K D).size + c + 4

def timeFactor (b c D K : ℕ) :=
  87 + (4*K+3) * ((33+80*(2*K)) * (6*c+1)^(2*K)+18) + timeCoeff (head b K) c D K

theorem footprint_bound (hd : d ≤ c*(N.log2+1)) (b K : ℕ) :
    footprint b d K ≤ spaceCoeff (head b K) c K * (N.log2+1)^(2*K) + 2 + c*(N.log2+1) := by
  unfold footprint source
  exact Nat.add_le_add (Nat.add_le_add_right (space_poly hd _ _) _) hd

theorem time_bound (hd : d ≤ c*(N.log2+1)) (b D K : ℕ) :
    86 + (4*K+3)*(rowBudget d (2*K)+18) +
      timeCoeff (head b K) c D K * (N.log2+1)^(2*K) + 1 ≤
      timeFactor b c D K * (N.log2+1)^(2*K) := by
  have h₁ := growth_bound 6 (2*K) (by omega) hd
  have h₂ : 1 ≤ (N.log2+1)^(2*K) := Nat.one_le_pow _ _ (by omega)
  have h₃ : rowBudget d (2*K) ≤ ((33+80*(2*K)) * (6*c+1)^(2*K)) * (N.log2+1)^(2*K) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h₁
  have h₄ : (4*K+3)*(rowBudget d (2*K)+18) ≤
      (4*K+3)*((33+80*(2*K)) * (6*c+1)^(2*K)+18) * (N.log2+1)^(2*K) := by
    rw [Nat.mul_assoc (4*K+3), Nat.add_mul _ 18]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [timeFactor, Nat.add_mul _ (timeCoeff (head b K) c D K), Nat.add_mul 87]
  omega

theorem resources (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1))
    (hL : N^degree b c A D h K ≤ L) :
    (process b K D).size ≤ L ∧ footprint b d K ≤ L ∧
    D^2 ≤ L ∧ d ≤ L ∧ 2^magnitudeBits N c A D h K ≤ L ∧
    atomBound A ≤ L ∧ atomBound A^(2*K) ≤ L := by
  let e := exponent (head b K) c A D h K
  have hn : 0 < N := by omega
  have he : ∀ j ≤ degree b c A D h K, N^j ≤ L :=
    fun _ hj => (Nat.pow_le_pow_right hn hj).trans hL
  obtain ⟨_, hs, hD, hdim, hmag⟩ := fixed_width (K := K) (base := head b K)
    (A := A) (D := D) (h := h) hN hd (le_refl (N^e))
  have heL := he e (by unfold e degree; omega)
  have hpow : 2^magnitudeBits N c A D h K ≤ L := hmag.trans heL
  have hsc := make_scale (A := A) (D := D) (h := h) (R := 0) hN hd (Nat.zero_le _) le_rfl le_rfl
  have hcoeff : atomBound A < 2^magnitudeBits N c A D h K :=
    bits_of_scale (e := 1) hN (by omega) (by simpa using hsc.atom)
  have hchoice := bits_of_scale hN (show 2*K ≤ 4+8*K by omega)
    (Nat.pow_le_pow_left hsc.atom (2*K))
  refine ⟨(fixed_le_pow hN _).trans (he _ (by unfold degree; omega)), ?_,
    hD.trans heL, hdim.trans heL, hpow, hcoeff.le.trans hpow, hchoice.le.trans hpow⟩
  have hpos : 1 ≤ N^e := Nat.one_le_pow _ _ hn
  apply le_trans _ (he (e+2) (by unfold degree e; omega))
  have hmul := Nat.mul_le_mul_left (N^e) (Nat.pow_le_pow_left hN 2)
  unfold footprint source
  rw [Nat.pow_add]
  omega

/-- Only d, the digit-array pointer, the raw signed rows and the target digits
    are supplied. The register and placeholder positions otherwise start at zero. -/
def initialRaw (b K : ℕ) (x : Digits d) (rs : Rows) : Store :=
  fun i =>
    if i = b then (d : ℤ)
    else if i = b+1 then (source b d K : ℤ)
    else if source b d K ≤ i then
      if hi : i-source b d K < d then x ⟨i-source b d K, hi⟩ else 0
    else if start b K ≤ i then (tape rs).getD (i-start b K) 0 else 0

theorem initialRaw_input {rs : Rows} (hw : (tape rs).length = words d K)
    (b : ℕ) (x : Digits d) : Input b K x rs (initialRaw b K x rs) := by
  have hh : b+1 < head b K := by unfold head; omega
  have ht := head_lt b K
  have hs := start_le b d K
  have hsep : start b K + (tape rs).length + 2 = source b d K := by rw [hw]; rfl
  constructor
  · simp [initialRaw]
  · simp [initialRaw]
  · apply has_of_get
    intro i hi
    simp [initialRaw, show start b K+i ≠ b by omega, show start b K+i ≠ b+1 by omega,
      show ¬source b d K ≤ start b K+i by omega]
  · intro i
    simp [initialRaw, show source b d K+i.val ≠ b by omega,
      show source b d K+i.val ≠ b+1 by omega]

theorem rows_fit {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {f : α → ℤ} {g : β → ℤ}
    (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1)) (hr : r.card ≤ N^2)
    (hx : ∀ i ∈ r, ∀ l, (x i.1 l).natAbs ≤ A)
    (hy : ∀ i ∈ r, ∀ l, (y i.2 l).natAbs ≤ A)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ N^h) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ N^h)
    (hj : J ≤ 2*K) (hL : 2^magnitudeBits N c A D h K ≤ L) :
    ∀ u ∈ rowsSpec J (expandedRead r x y f g), ∀ v ∈ u, v.natAbs ≤ L := by
  intro u hu v hv
  obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hu
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
  have hj'' := List.mem_range.mp hj'
  obtain ⟨_, _, _, ht, _, _⟩ := read_width (A := A) (D := D) (h := h) (K := K) (j := j)
    hN hd hr le_rfl le_rfl (by omega)
  exact (read_bound hx hy hf hg t).trans (ht.le.trans hL)

theorem raw_fit {rs : Rows} (hw : (tape rs).length ≤ L)
    (hr : ∀ u ∈ rs, ∀ v ∈ u, v.natAbs ≤ L) : ∀ v ∈ tape rs, v.natAbs ≤ L := by
  intro v hv
  obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp hv
  rcases List.mem_cons.mp h with h | h
  · have hs : u.length ≤ rowsSize rs := by
      clear hw hr h hv
      induction rs with
      | nil => simp at hu
      | cons w rs ih =>
        change u.length ≤ w.length + rowsSize rs
        rcases List.mem_cons.mp hu with rfl | hu
        · omega
        · exact (ih hu).trans (Nat.le_add_left _ _)
    rw [h, Int.natAbs_natCast]
    rw [tape_length] at hw
    omega
  · obtain ⟨z, hz, hm⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hr _ hu _ hz
    · exact Nat.zero_le _

theorem initialRaw_fits {rs : Rows} (hs : footprint b d K ≤ L)
    (hw : (tape rs).length = words d K)
    (hx : ∀ i, (x i).natAbs ≤ A) (hA : atomBound A ≤ L)
    (hr : ∀ u ∈ rs, ∀ v ∈ u, v.natAbs ≤ L) : Fits L (initialRaw b K x rs) := by
  have hlow : source b d K + d ≤ L := hs
  have hsize : (tape rs).length ≤ L := by unfold source space at hlow; omega
  have hraw := raw_fit hsize hr
  intro i
  unfold initialRaw
  split
  · rw [Int.natAbs_natCast]; omega
  split
  · rw [Int.natAbs_natCast]; omega
  split
  · split
    · exact (hx _).trans (by unfold atomBound at hA; omega)
    · exact Nat.zero_le _
  split
  · by_cases hi : i-start b K < (tape rs).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hraw _ (List.getElem_mem hi)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none
        (show (tape rs).length ≤ i-start b K by omega)]
  · exact Nat.zero_le _

end Word3.Zero.Low.Emit
