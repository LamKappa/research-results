import Word3.ZeroRamEmitFill

/-!
The shared RAM layout for coefficient emission and decoding. For degree cap K the
generator uses a static low register block. The decoder starts at the next register.
The raw packet follows the decoder window, then two spare locations and the target
digits. All addresses in the code tree are independent of d and the input data.
-/

namespace Word3.Zero.Low.Emit

open Word3.Ram Packet

variable {d j b H dat S L A a R J K c N : ℕ} {m : Store} {x : Digits d} {I : Store}

def head (b K : ℕ) := (b+5)+4*(2*K)+2
def start (b K : ℕ) := window (head b K) K
def source (b d K : ℕ) := space (head b K) d K + 2
def footprint (b d K : ℕ) := source b d K + d

def prepareRows (b K : ℕ) : Code :=
  .seq (.atom (.copy (head b K) b))
    (.seq (.atom (.const (b+2) 1))
      (.seq (.atom (.const (b+3) 2))
        (.seq (.atom (.const (b+4) (↑(start b K+2 : ℕ)))) (.atom (.const (b+5) 1)))))

def generate (b K : ℕ) : Code :=
  .seq (prepareRows b K) (fill b (b+5) (degrees K))

def process (b K D : ℕ) : Code := .seq (generate b K) (consume (head b K) K D)

structure Input (b K : ℕ) (x : Digits d) (rs : Rows) (m : Store) : Prop where
  dim : m b = (d : ℤ)
  ptr : m (b+1) = (source b d K : ℤ)
  raw : Has m (start b K) (tape rs)
  digit : ∀ i, m (source b d K+i.val) = x i

theorem head_lt (b K : ℕ) : head b K < start b K := by
  have h : head b K < output (head b K) K := by unfold output weights counts units; omega
  exact h.trans_le ((Nat.le_add_right _ 5).trans (le_max_right _ _))

theorem start_le (b d K : ℕ) : start b K + 2 ≤ source b d K := by
  unfold start source space
  omega

theorem degrees_length (K : ℕ) : (degrees K).length = 4*K+3 := by
  simp only [degrees, List.length_append, List.length_range]
  omega

theorem raw_spec (K : ℕ) (f g a : (j : ℕ) → Term d j → ℤ) :
    let u := rowsSpec (2*K) f
    let v := rowsSpec K g
    let w := rowsSpec K a
    let rs := u ++ (v ++ w)
    aligned d (2*K) (degrees K) rs ∧ (tape rs).length = words d K ∧
      withCoeffs x (degrees K) rs = packet K x u v w := by
  have he (us vs : Rows) : rowsSize (us ++ vs) = rowsSize us + rowsSize vs := by
    simp [rowsSize]
  have hl (j : ℕ) (f : (j : ℕ) → Term d j → ℤ) : (rowsSpec j f).length = j+1 := by
    simp [rowsSpec]
  have hi : K ≤ 2*K := by omega
  refine ⟨(aligned_spec le_rfl f).append ((aligned_spec hi g).append (aligned_spec hi a)),
    ?_, ?_⟩
  · simp only [tape_length, he, rowsSize_eq, List.length_append, hl, words, requestCount]
    omega
  · rw [degrees, coeffs_append (by rw [hl, List.length_range]),
      coeffs_append (by rw [hl, List.length_range]), coeffs_spec, coeffs_spec, coeffs_spec]
    rfl

theorem prepareRows_run {rs : Rows} (hin : Input b K x rs m)
    (hs : footprint b d K ≤ S) (hL : S ≤ L) :
    ∃ n, Run I R S L (prepareRows b K) m n 84 ∧ Environment b (source b d K) x n ∧
      n (b+4) = (↑(start b K+2 : ℕ)) ∧ n (b+5) = 1 ∧ n (head b K) = (d : ℤ) ∧
      Has n (start b K) (tape rs) := by
  have h₀ : b+5 < head b K := by unfold head; omega
  have h₁ := head_lt b K
  have h₂ := start_le b d K
  unfold footprint at hs
  let m₁ := set m (head b K) (m b)
  let m₂ := set m₁ (b+2) 1
  let m₃ := set m₂ (b+3) 2
  let m₄ := set m₃ (b+4) (↑(start b K+2 : ℕ))
  let m₅ := set m₄ (b+5) 1
  have r₁ : Run I R S L (.atom (.copy (head b K) b)) m m₁ 16 :=
    .atom ⟨by omega, by omega⟩ (by change (m b).natAbs ≤ L; rw [hin.dim, Int.natAbs_natCast]; omega)
  have r₂ : Run I R S L (.atom (.const (b+2) 1)) m₁ m₂ 16 :=
    .atom (by change b+2 < S; omega) (by change 1 ≤ L; omega)
  have r₃ : Run I R S L (.atom (.const (b+3) 2)) m₂ m₃ 16 :=
    .atom (by change b+3 < S; omega) (by change 2 ≤ L; omega)
  have r₄ : Run I R S L (.atom (.const (b+4) (↑(start b K+2 : ℕ)))) m₃ m₄ 16 :=
    .atom (by change b+4 < S; omega) (by
      change Int.natAbs (↑(start b K+2 : ℕ)) ≤ L
      rw [Int.natAbs_natCast]; omega)
  have r₅ : Run I R S L (.atom (.const (b+5) 1)) m₄ m₅ 16 :=
    .atom (by change b+5 < S; omega) (by change 1 ≤ L; omega)
  have hf : ∀ i, i ≤ b+1 ∨ head b K < i → m₅ i = m i := by
    intro i h
    exact (set_ne _ _ (by omega : i ≠ b+5)).trans ((set_ne _ _ (by omega : i ≠ b+4)).trans
      ((set_ne _ _ (by omega : i ≠ b+3)).trans ((set_ne _ _ (by omega : i ≠ b+2)).trans
        (set_ne _ _ (by omega : i ≠ head b K)))))
  refine ⟨m₅, .seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ r₅))), ⟨(hf _ (by omega)).trans hin.dim,
    (hf _ (by omega)).trans hin.ptr, ?_, ?_, fun i => (hf _ (by omega)).trans (hin.digit i)⟩,
    ?_, set_same _ _ _, ?_, hin.raw.move (fun i hi => hf i (by omega))⟩
  · exact (set_ne _ _ (by omega : b+2 ≠ b+5)).trans
      ((set_ne _ _ (by omega : b+2 ≠ b+4)).trans
        ((set_ne _ _ (by omega : b+2 ≠ b+3)).trans (set_same _ _ _)))
  · exact (set_ne _ _ (by omega : b+3 ≠ b+5)).trans
      ((set_ne _ _ (by omega : b+3 ≠ b+4)).trans (set_same _ _ _))
  · exact (set_ne _ _ (by omega : b+4 ≠ b+5)).trans (set_same _ _ _)
  · exact (set_ne _ _ (by omega : head b K ≠ b+5)).trans
      ((set_ne _ _ (by omega : head b K ≠ b+4)).trans
        ((set_ne _ _ (by omega : head b K ≠ b+3)).trans
          ((set_ne _ _ (by omega : head b K ≠ b+2)).trans ((set_same _ _ _).trans hin.dim))))

theorem generate_run {rs : Rows} (hin : Input b K x rs m)
    (hs : footprint b d K ≤ S) (hL : S ≤ L)
    (hx : ∀ i, (x i).natAbs ≤ A) (hc : atomBound A ≤ L) (hp : atomBound A^(2*K) ≤ L)
    (hrows : aligned d (2*K) (degrees K) rs) (ht : (tape rs).length = words d K) :
    ∃ n t, Run I R S L (generate b K) m n t ∧
      t ≤ 86 + (4*K+3)*(rowBudget d (2*K)+18) ∧ n (head b K) = (d : ℤ) ∧
      Has n (start b K) (serialize (withCoeffs x (degrees K) rs)) := by
  have hreg : Region b (head b K) (source b d K) S L A x := ⟨hs, hL, hx, hc⟩
  obtain ⟨n, hr, he, hptr, hw, hhead, hraw⟩ := prepareRows_run (I := I) (R := R) hin hs hL
  have hsep : start b K + (tape rs).length + 2 ≤ source b d K := by
    rw [ht]
    exact le_rfl
  obtain ⟨z, t, hr', ht', hdone, hf⟩ := fill_run (I := I) (R := R) (p := b+5)
    hreg (by omega) le_rfl hp hrows he hptr hw (head_lt _ _).le hsep hraw
  rw [degrees_length] at ht'
  exact ⟨z, _, .seq hr hr', by omega,
    (hf _ le_rfl (head_lt _ _)).trans hhead, hdone⟩

end Word3.Zero.Low.Emit
