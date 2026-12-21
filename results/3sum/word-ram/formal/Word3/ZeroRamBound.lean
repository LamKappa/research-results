import Word3.ZeroRamTerminal

/-!
One exponent for the code literals, workspace addresses, packet data, and signed
temporaries. Its arguments are all fixed problem or calling-convention constants.
-/

namespace Word3.Zero.Low.Packet

open Word3.Ram

variable {α β : Type*} {base d K c A D N h L p a s R : ℕ} {I m : Store}

def exponent (base c A D h K : ℕ) :=
  1 + (consume base K D).size + c + D^2 + spaceCoeff base c K + 2*K +
    2*(scaleExp c A D h * (4+8*K) + 1)

theorem exponent_pos (base c A D h K : ℕ) : 0 < exponent base c A D h K := by
  unfold exponent
  omega

theorem fixed_width (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1))
    (hL : N^exponent base c A D h K ≤ L) :
    (consume base K D).size ≤ L ∧ space base d K ≤ L ∧
    D^2 ≤ L ∧ d ≤ L ∧ 2^magnitudeBits N c A D h K ≤ L := by
  have hpos : 0 < N := by omega
  have he : ∀ j ≤ exponent base c A D h K, N^j ≤ L :=
    fun _ hj => (Nat.pow_le_pow_right hpos hj).trans hL
  have hl : N.log2+1 ≤ N := Nat.add_one_le_iff.mpr
    ((Nat.log2_lt (by omega : N ≠ 0)).mpr Nat.lt_two_pow_self)
  refine ⟨(fixed_le_pow hN _).trans (he _ (by unfold exponent; omega)), ?_,
    (fixed_le_pow hN _).trans (he _ (by unfold exponent; omega)), ?_, ?_⟩
  · apply (space_poly hd _ _).trans
    apply le_trans _ (he (spaceCoeff base c K + 2*K) (by unfold exponent; omega))
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (fixed_le_pow hN _) (Nat.pow_le_pow_left hl _)
  · apply hd.trans
    apply le_trans _ (he (c+1) (by unfold exponent; omega))
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul (fixed_le_pow hN _) hl
  · have hpow : 2^(N.log2+1) ≤ N^2 := by
      rw [Nat.pow_succ, Nat.pow_two]
      exact Nat.mul_le_mul (Nat.log2_self_le (by omega)) hN
    apply le_trans _ (he (2*(scaleExp c A D h * (4+8*K)+1)) (by unfold exponent; omega))
    rw [magnitudeBits, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left hpow _

/-- Concrete finite input state for a standalone terminal invocation. The low
    window is clear except for d. The packed data begin at a fixed offset. -/
def initial (base K d : ℕ) (xs : List ℤ) : Store :=
  fun i => if i = base then (d : ℤ)
           else if window base K ≤ i then xs.getD (i-window base K) 0 else 0

theorem initial_head (base K d : ℕ) (xs : List ℤ) :
    initial base K d xs base = (d : ℤ) := by simp [initial]

theorem has_of_get {xs : List ℤ} (h : ∀ j < xs.length, m (a+j) = xs.getD j 0) :
    Has m a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨h 0 (by simp), ih ?_⟩
    intro j hj
    rw [show a+1+j = a+(j+1) by omega]
    simpa [List.getD_eq_getElem?_getD] using h (j+1) (by simpa using hj)

theorem initial_packet (base K d : ℕ) (xs : List ℤ) :
    Has (initial base K d xs) (window base K) xs := by
  apply has_of_get
  intro j _
  have hx : output base K + 5 ≤ window base K := le_max_right _ _
  have hy : base+1 < output base K := by unfold output weights counts units; omega
  simp [initial, show window base K + j ≠ base by omega]

theorem serialized_fits {rs : List Row} (ht : (serialize rs).length ≤ L)
    (hs : ∀ u ∈ rs, Small L u) : ∀ x ∈ serialize rs, x.natAbs ≤ L := by
  intro x hx
  obtain ⟨u, hu, hx'⟩ := List.mem_flatMap.mp hx
  rcases List.mem_cons.mp hx' with hx' | hx'
  · have hsize : u.length ≤ entries rs := by
      clear hx' ht hs hx
      induction rs with
      | nil => simp at hu
      | cons v rs ih =>
        change u.length ≤ v.length + entries rs
        rcases List.mem_cons.mp hu with rfl | h
        · omega
        · exact (ih h).trans (Nat.le_add_left _ _)
    rw [hx', Int.natAbs_natCast]
    rw [serialize_length] at ht
    omega
  · obtain ⟨v, hv, hx''⟩ := List.mem_flatMap.mp hx'
    obtain ⟨hf, hg⟩ := (hs u hu).1 v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx''
    rcases hx'' with rfl | rfl
    · exact hf
    · exact hg

theorem initial_fits {xs : List ℤ} (hd : d ≤ L) (hx : ∀ x ∈ xs, x.natAbs ≤ L) :
    Fits L (initial base K d xs) := by
  intro i
  unfold initial
  split
  · rwa [Int.natAbs_natCast]
  · split
    · by_cases hi : i-window base K < xs.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact hx _ (List.getElem_mem hi)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none
          (show xs.length ≤ i-window base K by omega)]
    · exact Nat.zero_le _

/-- Deterministic, same-run statement on the shared machine. The supplied packet
    is an intermediate interface. The upstream product still has to generate it
    from the original three lists. There is no uncharged callback in this code. -/
theorem physical_terminal {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {z : Digits d} {f a : α → ℤ} {g b : β → ℤ} {us vs ws : Rows}
    (hp : 2*D < p) (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1)) (hr : r.card ≤ N^2)
    (hx : ∀ i ∈ r, ∀ l, (x i.1 l).natAbs ≤ A)
    (hy : ∀ i ∈ r, ∀ l, (y i.2 l).natAbs ≤ A)
    (hz : ∀ l, (z l).natAbs ≤ A)
    (he : ∀ i ∈ r, ∀ l, (discrepancy x y z i l).natAbs ≤ D)
    (hk : (r.image fun i => residues p (discrepancy x y z i)).card ≤ K)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ N^h) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ N^h)
    (ha : ∀ i ∈ r, (a i.1).natAbs ≤ N^h) (hb : ∀ i ∈ r, (b i.2).natAbs ≤ N^h)
    (hu : us = rowsSpec (2*K) (expandedRead r x y (fun _ => 1) (fun _ => 1)))
    (hv : vs = rowsSpec K (expandedRead r x y f g))
    (hw : ws = rowsSpec K (expandedRead r x y a b))
    (base : ℕ) (I : Store) (R : ℕ) :
    let L := N^exponent base c A D h K
    let m := initial base K d (serialize (packet K z us vs ws))
    let s := space base d K
    (consume base K D).size ≤ L ∧ s ≤ L ∧ s ≤ spaceCoeff base c K * (N.log2+1)^(2*K) ∧
    Fits L m ∧ ∃ n t, Run I R s L (consume base K D) m n t ∧ Fits L n ∧
      t ≤ timeCoeff base c D K * (N.log2+1)^(2*K) ∧
      n (output base K) =
        (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer f g i else 0) ∧
      n (output base K+1) =
        (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer a b i else 0) := by
  let L := N^exponent base c A D h K
  let m := initial base K d (serialize (packet K z us vs ws))
  obtain ⟨hcode, hs, hD, hd', hL⟩ := fixed_width (K := K) (base := base) (A := A)
    (D := D) (h := h) hN hd (le_refl L)
  have hmag : 2^magnitudeBits N c A D h K ≤ L+1 := hL.trans (Nat.le_succ _)
  have hone : 1 ≤ N^h := Nat.one_le_pow _ _ (by omega)
  have hc : ∀ u ∈ packet K z us vs ws, Small L u := by
    intro u hmem
    rw [packet, hu, hv, hw, List.mem_append, List.mem_append] at hmem
    rcases hmem with hmem | hmem | hmem
    · exact columns_small hN hd hr hx hy hz (fun _ _ => hone) (fun _ _ => hone)
        le_rfl hmag u hmem
    · exact columns_small hN hd hr hx hy hz hf hg (by omega) hmag u hmem
    · exact columns_small hN hd hr hx hy hz ha hb (by omega) hmag u hmem
  have hwords : (serialize (packet K z us vs ws)).length ≤ L := by
    rw [hu, hv, hw, packet_size]
    exact (Nat.le_add_left _ _).trans hs
  have hfit : Fits L m := initial_fits hd' (serialized_fits hwords hc)
  obtain ⟨n, t, hrun, ht, h₁, h₂⟩ := consume_run (I := I) (R := R)
    hp hN hd hr hx hy hz he hk hf hg ha hb hu hv hw (initial_head _ _ _ _)
    (initial_packet _ _ _ _) le_rfl hs hD hmag
  exact ⟨hcode, hs, space_poly hd _ _, hfit, n, t, hrun, hrun.safe hfit, ht, h₁, h₂⟩

end Word3.Zero.Low.Packet
