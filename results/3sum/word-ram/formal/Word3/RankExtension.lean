import Word3.RankMenu
import Word3.RankPolynomial
import Mathlib.RingTheory.AdjoinRoot

/-!
Actual menu on short coefficient vectors. AdjoinRoot and quotient field
duals are used for proof only. The row calculation uses sums, products,
coordinate selection, and iterations on (Fin a → ZMod p).
-/

namespace Word3.Rank
open Finset Polynomial

variable {p a d K : ℕ} [hp : Fact p.Prime]

def shiftColumn (b : Dig p a) (i : Fin a) : Dig p a :=
  if h : i.val + 1 < a then Pi.single ⟨i.val+1,h⟩ 1 else -b

def shift (b x : Dig p a) : Dig p a :=
  ∑ i, x i • shiftColumn b i

def extMul (b u v : Dig p a) : Dig p a :=
  ∑ i, u i • ((shift b)^[i.val] v)

def coefficient (ha : 0 < a) (b u v : Dig p a) (i : ℕ) : ZMod p :=
  ((extMul b u)^[i] v) ⟨0,ha⟩

def wordRows (ha : 0 < a) (b : Dig p a) (uv : Dig p a × Dig p a) : Row p d where
  toFun x := ∑ i, x i * coefficient ha b uv.1 uv.2 i.val
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' r x := by simp [mul_sum,mul_assoc]

section Decode

variable (b : Dig p a) [Fact (Irreducible (modulus b))]

noncomputable def decode : Dig p a →ₗ[ZMod p] AdjoinRoot (modulus b) :=
  evalDigits (AdjoinRoot.root (modulus b))

theorem decode_mk (x : Dig p a) :
    decode b x = AdjoinRoot.mk (modulus b) (wordPoly x) := by
  change ∑ i, x i • (AdjoinRoot.root (modulus b))^i.val = _
  simp only [wordPoly, ← C_mul_X_pow_eq_monomial,map_sum,map_mul,map_pow,
    AdjoinRoot.mk_C,AdjoinRoot.mk_X,Algebra.smul_def,AdjoinRoot.algebraMap_eq]

theorem decode_bijective (ha : 0 < a) : Function.Bijective (decode b) := by
  let g := modulus b
  have hg : g.Monic := modulus_monic b
  have hd : g.natDegree = a := modulus_degree b
  have trunc (x : Dig p a) :
      AdjoinRoot.modByMonicHom hg (decode b x) = wordPoly x := by
    rw [decode_mk, AdjoinRoot.modByMonicHom_mk]
    apply (modByMonic_eq_self_iff hg).mpr
    rw [degree_eq_natDegree hg.ne_zero,hd]
    exact wordPoly_degree x
  constructor
  · intro x y he
    have h : wordPoly x = wordPoly y := (trunc x).symm.trans
      ((congrArg (AdjoinRoot.modByMonicHom hg) he).trans (trunc y))
    funext i
    simpa [wordPoly_coeff,atDegree] using congrArg (fun f : (ZMod p)[X] => f.coeff i.val) h
  · intro z
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective z
    have hg1 : g ≠ 1 := by
      intro he
      rw [he, natDegree_one] at hd
      omega
    have hq : (q %ₘ g).natDegree < a := (natDegree_modByMonic_lt q hg hg1).trans_eq hd
    refine ⟨fun i => (q %ₘ g).coeff i.val,?_⟩
    rw [decode_mk,wordPoly_recover hq]
    simpa only [AdjoinRoot.modByMonicHom_mk] using AdjoinRoot.mk_leftInverse hg (AdjoinRoot.mk g q)

theorem decode_single (i : Fin a) :
    decode b (Pi.single i 1) = (AdjoinRoot.root (modulus b))^i.val := by
  change ∑ j, (Pi.single i (1 : ZMod p) : Dig p a) j •
    (AdjoinRoot.root (modulus b)) ^ j.val = _
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  simp [Pi.single_eq_of_ne hj]

theorem decode_top : decode b (-b) = (AdjoinRoot.root (modulus b))^a := by
  have h := AdjoinRoot.mk_self (f := modulus b)
  change AdjoinRoot.mk (modulus b) (X^a + wordPoly b) = 0 at h
  rw [map_add,map_pow,AdjoinRoot.mk_X] at h
  rw [map_neg,decode_mk]
  exact (eq_neg_of_add_eq_zero_left h).symm

theorem decode_column (i : Fin a) :
    decode b (shiftColumn b i) = (AdjoinRoot.root (modulus b))^(i.val+1) := by
  unfold shiftColumn
  split
  · exact decode_single b _
  · rw [decode_top]
    congr
    omega

theorem decode_shift (x : Dig p a) :
    decode b (shift b x) = decode b x * AdjoinRoot.root (modulus b) := by
  rw [shift,map_sum]
  simp_rw [map_smul,decode_column,pow_succ,← smul_mul_assoc,← sum_mul]
  rfl

theorem decode_iterate (f : Dig p a → Dig p a) (u : AdjoinRoot (modulus b))
    (h : ∀ v, decode b (f v) = decode b v * u) (v : Dig p a) (i : ℕ) :
    decode b (f^[i] v) = decode b v * u^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply',h,ih,pow_succ,mul_assoc]

theorem decode_extMul (u v : Dig p a) :
    decode b (extMul b u v) = decode b v * decode b u := by
  rw [extMul, map_sum]
  simp_rw [map_smul,decode_iterate b _ _ (decode_shift b),← mul_smul_comm,← mul_sum]
  rfl

end Decode

theorem Balanced.reindex {M N : Type} [Fintype M] [Fintype N] {r : M → Row p d}
    {s : N → Row p d} (hr : Balanced r K) (e : N ≃ M) (he : ∀ i, s i = r (e i)) :
    Balanced s K := by
  intro I _ _ x hI hx t
  rw [Fintype.card_congr e]
  apply le_trans _ (hr I x hI hx t)
  apply Nat.mul_le_mul_right
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, by rw [← he]; exact (mem_filter.mp hi).2⟩

theorem wordRows_balanced (ha : 0 < a) (b : Dig p a) (hb : Irreducible (modulus b))
    (hsize : p^(2*K)*d ≤ p^a) : Balanced (wordRows (d := d) ha b) K := by
  let : Fact (Irreducible (modulus b)) := ⟨hb⟩
  let e := LinearEquiv.ofBijective (decode b) (decode_bijective b ha)
  let : Fintype (AdjoinRoot (modulus b)) := Fintype.ofEquiv (Dig p a) e.toEquiv
  let ρ : AdjoinRoot (modulus b) →ₗ[ZMod p] ZMod p :=
    (LinearMap.proj ⟨0,ha⟩).comp e.symm.toLinearMap
  have hρ : ∃ r, ρ r ≠ 0 := by
    refine ⟨e (fun _ => 1),?_⟩
    change e.symm (e (fun _ => 1)) ⟨0,ha⟩ ≠ 0
    rw [e.symm_apply_apply]
    exact one_ne_zero
  have hsize' : p^(2*K)*d ≤ Fintype.card (AdjoinRoot (modulus b)) := by
    rw [← Fintype.card_congr e.toEquiv,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    exact hsize
  apply (polynomialRows_balanced hρ hsize').reindex (Equiv.prodCongr e.toEquiv e.toEquiv)
  intro uv
  apply LinearMap.ext
  intro x
  rw [polynomialRows_apply]
  change ∑ i, x i * coefficient ha b uv.1 uv.2 i.val = _
  apply sum_congr rfl
  intro i _
  apply congrArg (fun r => x i * r)
  change coefficient ha b uv.1 uv.2 i.val =
    e.symm (decode b uv.2 * (decode b uv.1)^i.val) ⟨0,ha⟩
  rw [← decode_iterate b _ _ (decode_extMul b uv.1)]
  change _ = e.symm (e _) ⟨0,ha⟩
  rw [e.symm_apply_apply]
  rfl

end Word3.Rank
