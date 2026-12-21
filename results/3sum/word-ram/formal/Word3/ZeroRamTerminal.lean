import Word3.ZeroRamPacket

/-!
The complete terminal packet consumer. A fixed code tree takes d and the packet
of signed readouts and target coefficients. It computes the score cap, traverses
the physical packet, writes the three moment blocks, and performs the search.
Both reported outputs refer to that same execution.
-/

namespace Word3.Zero.Low.Packet

open Word3.Ram

def window (base K : ℕ) := max (required base K) (output base K + 5)
def words (d K : ℕ) := 4*K + 3 + 2*requestCount d K
def space (base d K : ℕ) := window base K + words d K
def prepare (base K D : ℕ) : Code :=
  .seq (.atom (.const (base+1) (↑(D^2 : ℕ))))
    (.seq (.atom (.bin base .mul base (base+1)))
      (.atom (.const (output base K) (window base K : ℤ))))
def consume (base K D : ℕ) : Code :=
  .seq (prepare base K D)
    (.seq (batch (output base K) (units base) (4*K+3)) (decode base K))

def timeCoeff (base c D K : ℕ) :=
  122*queryCoeff c K + (72*(4*K+3)+70) + decoderCoeff base c D K

def spaceCoeff (base c K : ℕ) :=
  window base K + (4*K+3) + 2*queryCoeff c K

variable {α β : Type*} {base d j J K c A D N h L p a s R : ℕ} {I m : Store}

theorem packet_size (z : Digits d) (f g a : (j : ℕ) → Term d j → ℤ) (K : ℕ) :
    (serialize (packet K z (rowsSpec (2*K) f) (rowsSpec K g) (rowsSpec K a))).length =
      words d K := by
  rw [serialize_length, packet_length, packet_entries, words]

theorem space_poly (hd : d ≤ c*(N.log2+1)) (base K : ℕ) :
    space base d K ≤ spaceCoeff base c K * (N.log2+1)^(2*K) := by
  have h₁ := queries_poly (by omega) hd K
  have h₂ : window base K + (4*K+3) ≤ (window base K + (4*K+3))*(N.log2+1)^(2*K) := by
    simpa using Nat.mul_le_mul_left (window base K + (4*K+3))
      (Nat.one_le_pow (2*K) (N.log2+1) (by omega))
  rw [space, words, ← Nat.add_assoc, spaceCoeff, Nat.add_mul, Nat.mul_assoc 2 (queryCoeff c K)]
  exact Nat.add_le_add h₂ (Nat.mul_le_mul_left 2 h₁)

theorem prepare_run {xs : List ℤ} (hm : m base = (d : ℤ))
    (ht : Has m (window base K) xs) (hs : window base K ≤ s)
    (hL : window base K ≤ L) (hD : D^2 ≤ L) (hB : d*D^2 ≤ L) :
    ∃ n, Run I R s L (prepare base K D) m n 50 ∧
      n base = (↑(d*D^2 : ℕ)) ∧ n (output base K) = (window base K : ℤ) ∧
      Has n (window base K) xs := by
  have hl : base+1 < output base K := by unfold output weights counts units; omega
  have ho : output base K + 5 ≤ window base K := le_max_right _ _
  let x := set m (base+1) (↑(D^2 : ℕ))
  let y := set x base (↑(d*D^2 : ℕ))
  let z := set y (output base K) (window base K : ℤ)
  have h₁ : Run I R s L (.atom (.const (base+1) (↑(D^2 : ℕ)))) m x 16 :=
    .atom (by change base+1 < s; omega) (by change Int.natAbs (↑(D^2 : ℕ)) ≤ L; simpa using hD)
  let step := Instr.bin base .mul base (base+1)
  have hval : Instr.value I x step = (↑(d*D^2 : ℕ)) := by
    change x base * x (base+1) = _
    rw [show x base = (d : ℤ) from (set_ne _ _ (by omega)).trans hm,
      show x (base+1) = (↑(D^2 : ℕ)) from set_same _ _ _, Int.natCast_mul]
  have h₂ : Run I R s L (.atom step) x y 16 := by
    have hy : step.step I x = y := by rw [Instr.step, hval]; rfl
    rw [← hy]
    exact .atom ⟨by omega, by omega, by omega⟩ (by rwa [hval, Int.natAbs_natCast])
  have h₃ : Run I R s L (.atom (.const (output base K) (window base K : ℤ))) y z 16 :=
    .atom (by change output base K < s; omega)
      (by change Int.natAbs (window base K : ℤ) ≤ L; rwa [Int.natAbs_natCast])
  refine ⟨z, .seq h₁ (.seq h₂ h₃), (set_ne _ _ (by omega)).trans (set_same _ _ _),
    set_same _ _ _, ht.move ?_⟩
  intro i hi
  exact (set_ne _ _ (by omega : i ≠ output base K)).trans
    ((set_ne _ _ (by omega : i ≠ base)).trans (set_ne _ _ (by omega : i ≠ base+1)))

theorem consume_run {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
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
    (hm : m base = (d : ℤ)) (ht : Has m (window base K) (serialize (packet K z us vs ws)))
    (hs : space base d K ≤ s) (hsL : space base d K ≤ L)
    (hD : D^2 ≤ L) (hL : 2^magnitudeBits N c A D h K ≤ L + 1) :
    ∃ n t, Run I R s L (consume base K D) m n t ∧
      t ≤ timeCoeff base c D K * (N.log2+1)^(2*K) ∧
      n (output base K) =
        (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer f g i else 0) ∧
      n (output base K+1) =
        (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer a b i else 0) := by
  have hwords : (serialize (packet K z us vs ws)).length = words d K := by
    rw [hu, hv, hw, packet_size]
  have hentries : entries (packet K z us vs ws) = requestCount d K := by
    rw [hu, hv, hw, packet_entries]
  have hone : 1 ≤ N^h := Nat.one_le_pow _ _ (by omega)
  have hc : ∀ u ∈ packet K z us vs ws, Small L u := by
    intro u h
    rw [packet, hu, hv, hw, List.mem_append, List.mem_append] at h
    rcases h with h | h | h
    · exact columns_small hN hd hr hx hy hz (fun _ _ => hone) (fun _ _ => hone)
        le_rfl hL u h
    · exact columns_small hN hd hr hx hy hz hf hg (by omega) hL u h
    · exact columns_small hN hd hr hx hy hz ha hb (by omega) hL u h
  have hscl := make_scale (A := A) (D := D) (h := h) hN hd hr le_rfl le_rfl
  have hB : d*D^2 ≤ L := by
    have hx' : d*D^2+1 < 2^magnitudeBits N c A D h K :=
      bits_of_scale (e := 1) hN (by omega) (by simpa using hscl.score)
    omega
  have hlo : output base K + 5 ≤ window base K := le_max_right _ _
  have htop : required base K ≤ window base K := le_max_left _ _
  unfold space at hs hsL
  obtain ⟨x₀, hstart, hbase, hptr, hpacket⟩ :=
    prepare_run (I := I) (R := R) (s := s) hm ht (by omega) (by omega) hD hB
  have hdst : units base + (packet K z us vs ws).length ≤ output base K := by
    rw [packet_length]
    unfold output weights counts
    omega
  obtain ⟨x₁, hbatch, _, htotal, hframe⟩ := batch_run (I := I) (r := R) (s := s)
    (L := L) hdst hlo (by omega) (by omega) hptr hpacket hc
  have hinit := (hframe base (.inl (by unfold units; omega))).trans hbase
  have hready := ready_of_packet hinit htotal
  obtain ⟨n, t, hdecode, ht', hv₁, hv₂, _⟩ := decode_rows (I := I) (R := R) (s := s)
    hp hN hd hr he hk hf hg ha hb hu hv hw hready (by omega) hL
  rw [packet_length, hentries] at hbatch
  refine ⟨n, _, .seq hstart (.seq hbatch hdecode), ?_, hv₁, hv₂⟩
  have h₁ : requestCount d K ≤ queryCoeff c K * (N.log2+1)^(2*K) :=
    queries_poly (by omega) hd K
  have h₂ := ht'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    (show K ≤ 2*K by omega)))
  have h₃ : 72*(4*K+3)+70 ≤ (72*(4*K+3)+70)*(N.log2+1)^(2*K) := by
    simpa using Nat.mul_le_mul_left (72*(4*K+3)+70) (Nat.one_le_pow (2*K) (N.log2+1) (by omega))
  rw [timeCoeff, Nat.add_mul, Nat.add_mul (122*queryCoeff c K), Nat.mul_assoc 122 (queryCoeff c K)]
  omega

end Word3.Zero.Low.Packet
