import Evidence.RootImport
import Evidence.Spectrum

namespace Evidence.Band
open RealT4 RealT4.AP

variable {p s D : ℕ} [Fact p.Prime] {g : ZMod p}

/-- A lifted wire matrix need not be symmetric over the integers. -/
def Reduced (g : ZMod p) (s : ℕ) (M : Matrix) : Prop :=
  ∀ i < s, ∀ j < s, (M i j : ZMod p) = g⁻¹^(i*j)

theorem orthogonal (hg : IsPrimitiveRoot g s) (hs : s=p-1) {i t : ℕ}
    (hi : i<s) (ht : t<s) :
    (∑ a ∈ Finset.range s, g^(t*a)*g⁻¹^(i*a)) =
    if i=t then (-1:ZMod p) else 0 := by
  have h0 : g ≠ 0 := by
    intro he
    have hp := hg.pow_eq_one
    rw [he,zero_pow (by omega : s ≠ 0)] at hp
    exact zero_ne_one hp
  have he : (s:ZMod p) = -1 := by
    have e : s+1=p := by omega
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one (R:=ZMod p),← Nat.cast_add,e,ZMod.natCast_self]
  let z := g^t*(g^i)⁻¹
  have hz : z^s=1 := by
    unfold z
    rw [mul_pow,inv_pow,← pow_mul,← pow_mul, Nat.mul_comm t,Nat.mul_comm i,
      pow_mul,pow_mul,hg.pow_eq_one,one_pow,one_pow,inv_one,mul_one]
  have aux : ∀ a : ℕ, g^(t*a)*g⁻¹^(i*a)=z^a := by
    intro a; unfold z; rw [pow_mul,pow_mul,inv_pow,mul_pow]
  simp only [aux]
  split
  next h =>
    subst i
    have h1 : z=1 := mul_inv_cancel₀ (pow_ne_zero _ h0)
    simp [h1,he]
  next h =>
    have nz : z ≠ 1 := by
      intro h1
      have ht' : g^t = g^i := by
        have q := congrArg (fun y => y*g^i) h1
        dsimp [z] at q
        simpa [mul_assoc,inv_mul_cancel₀ (pow_ne_zero i h0)] using q
      exact h (hg.pow_inj ht hi ht').symm
    exact (mul_eq_zero.mp (show (∑ a ∈ Finset.range s, z^a)*(z-1)=0 by
      rw [geom_sum_mul,hz,sub_self])).resolve_right (sub_ne_zero.mpr nz)

def point (g : ZMod p) (D t v e : ℕ) : ZMod p :=
  if e%D=v then g^(t*(e/D)) else 0

theorem pairEval {M : Matrix} (h : Reduced g s M) (hg : IsPrimitiveRoot g s)
    (hs : s=p-1) {i j t v : ℕ} (hi : i<s) (hj : j<s) (ht : t<s) (hv : v<D) (w : ℕ) :
    (∑ a ∈ Finset.range s, ∑ b ∈ Finset.range s,
      point g D t w ((a+b)*D+v) * (M a i : ZMod p) * (M j b : ZMod p)) =
      if i=t ∧ j=t ∧ v=w then (1:ZMod p) else 0 := by
  have hd : 0 < D := by omega
  have aux : ∀ a b, point g D t w ((a+b)*D+v) =
      if v=w then g^(t*a) * g^(t*b) else 0 := by
    intro a b
    rw [point,Nat.mul_comm _ D, Nat.mul_add_mod, Nat.mul_add_div hd,Nat.mod_eq_of_lt hv,
      Nat.div_eq_of_lt hv,Nat.add_zero,Nat.mul_add,pow_add]
  by_cases he : v=w
  · simp only [show v=w ↔ True from iff_true_intro he,and_true]
    have eq := congrArg₂ (· * ·) (orthogonal hg hs hi ht) (orthogonal hg hs hj ht)
    rw [Finset.sum_mul] at eq
    rw [show (if i=t ∧ j=t then (1:ZMod p) else 0) =
           (if i=t then -1 else 0)*(if j=t then -1 else 0) by split_ifs <;> simp_all]
    rw [← eq]
    apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b hb
    rw [aux,ite_eq_left he,h a (Finset.mem_range.mp ha) i hi,h j hj b (Finset.mem_range.mp hb),Nat.mul_comm a i]
    ring
  · simp [aux,he]

end Evidence.Band
