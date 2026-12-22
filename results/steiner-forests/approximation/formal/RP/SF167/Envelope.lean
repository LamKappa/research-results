import RP.SF167.ExplicitSize

/-! The encoded length, in the number of edges and demand records and
the binary tariff input. This estimate does not expand the recursion depth. -/
namespace R67.Wire
open Input.Sparse

def envelope (N B : ℕ) := B+N

theorem width_mono {a b : ℕ} (h : a ≤ b) : widthOf a ≤ widthOf b :=
  (width_iff ..).mpr (h.trans ((width_iff ..).mp le_rfl))

theorem width_bounds {N B : ℕ} (hn : 2 ≤ N) :
    1 ≤ widthOf N ∧ widthOf N ≤ N ∧ N ≤ envelope N B := by
  have h1 : 1 ≤ widthOf N := by
    by_contra! hh
    have he := (width_iff 0 N).mp (by omega)
    simp at he
    omega
  exact ⟨h1,(width_iff ..).mpr (Nat.lt_pow_self (by decide)).le,Nat.le_add_left ..⟩

theorem peak_bound {m d N : ℕ} (hn : 2 ≤ N) (hm : m+d ≤ N) :
    widthOf (peak m d) ≤ 4*widthOf N := by
  have h (k : ℕ) (hk : N ≤ k) : peak m d ≤ 2^2*k^2 := by
    have h₁ := hm.trans hk
    have hp : 1 ≤ k^2 := Nat.one_le_pow _ _ (by omega)
    have h₂ := Nat.mul_le_mul (show m ≤ k by omega) (Nat.mul_le_mul_left 2 h₁)
    unfold peak
    linarith only [hp,h₂]
  have h2 : widthOf (peak m d) ≤ 2+2*widthOf N := by
    rw [width_iff,pow_add,Nat.mul_comm 2,pow_mul]
    exact h _ ((width_iff ..).mp le_rfl)
  have hp := (width_bounds (B:=0) hn).1
  omega

theorem charge_bound {m d N b B t : ℕ} (hn : 2 ≤ N) (hm : m+d ≤ N)
    (hb : b=B+2*m+432+widthOf (peak m d)) :
    charge m d t b ≤ (1000+448*t)*envelope N B := by
  obtain ⟨_,hN,he⟩ := width_bounds (B:=B) hn
  have h1 := width_mono (show m ≤ N by omega)
  have h2 := width_mono (show d ≤ N by omega)
  have h3 := peak_bound hn hm
  have h4 : 2 ≤ envelope N B := hn.trans he
  have h5 : 448*t ≤ 448*t*envelope N B :=
    le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have h6 : B ≤ envelope N B := Nat.le_add_right ..
  unfold charge idCost
  linarith only [hm,hN,he,h1,h2,h3,h4,h5,h6,hb,show m ≤ N by omega,show d ≤ N by omega]

theorem volume_bound {m d N b B t : ℕ} (hn : 2 ≤ N) (hm : m+d ≤ N)
    (hb : b=B+2*m+432+widthOf (peak m d)) (c : ℕ) :
    volume m d t b (N^2) (c*N^2) ≤
      (4+4*c)*(1000+448*t) * N^4 * envelope N B := by
  let K := (1000+448*t)*envelope N B
  have hc : charge m d t b ≤ K := charge_bound hn hm hb
  have he : 1 ≤ K := by
    have hx := (width_bounds (B:=B) hn).2.2
    have := Nat.mul_le_mul (show 1 ≤ 1000+448*t by omega)
      (show 1 ≤ envelope N B by omega)
    simpa [K] using this
  have hp : 1 ≤ N^2 := Nat.one_le_pow _ _ (by omega)
  have hp' : N^2 ≤ N^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have ht : 1 ≤ N^2*K := by simpa using Nat.mul_le_mul hp he
  have hr : (2+N^2)*charge m d t b+1 ≤ 4*N^2*K := by
    have h := Nat.mul_le_mul (show 2+N^2 ≤ 3*N^2 by omega) hc
    linarith only [ht,h]
  have ha : (1+m)*charge m d t b ≤ 2*N^4*K :=
    Nat.mul_le_mul (by have hv : N ≤ N^2 := Nat.le_self_pow (by decide) _;omega) hc
  have hq := Nat.mul_le_mul_left (c*N^2) hr
  have h4 : 1 ≤ N^4*K := ht.trans (Nat.mul_le_mul_right _ hp')
  unfold volume
  calc
    _ ≤ 2*N^4*K + (N^4*K + c*N^2*(4*N^2*K)) :=
      Nat.add_le_add ha (Nat.add_le_add h4 hq)
    _ ≤ _ := by
      have hz : 0 ≤ N^4*K := Nat.zero_le _
      unfold K at *
      linarith only [hz]

end R67.Wire

namespace R67.Input.Sparse
/-- One constant for all graph sizes, ID widths, demand lists and rational costs. -/
theorem storage :
    ∃ C : ℕ, ∀ {n} (a : Instance n),
        (encode a).length ≤ C*extent a^4 * (a.numBits+a.denBits+extent a) := by
  obtain ⟨c,hc⟩ := bit_size
  refine ⟨(4+4*c)*(1000+448*depth),?_⟩
  intro n a
  have h1 : 2 ≤ extent a := by unfold extent;omega
  have h2 : a.edges.length+a.needs.length ≤ extent a := by unfold extent;omega
  exact (hc a).trans (Wire.volume_bound (B:=a.numBits+a.denBits) h1 h2 rfl c)
end R67.Input.Sparse
