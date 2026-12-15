import Evidence.PrimeSearch
import Evidence.PrimePower

/-! The generator search tests all residues. It never enumerates a full
power table for a candidate. The factor list is built once, before the
scan of residues, and passed by reference. -/

namespace MinPlus.PrimeSetup
open RealT4

def avoids (n p a : ℕ) : List ℕ → Run Bool
  | [] => ⟨true,tick n⟩
  | q::qs =>
    let u := power n p a ((p-1)/q)
    let v := avoids n p a qs
    ⟨decide (u.val ≠ 1) && v.val, u.cost + v.cost + tick (max n q)⟩

theorem avoids_spec {n p a : ℕ} (hp : 1 < p) (ds : List ℕ) :
    (avoids n p a ds).val = true ↔ ∀ q ∈ ds, (a : ZMod p)^((p-1)/q) ≠ 1 := by
  induction ds with
  | nil => simp [avoids]
  | cons q qs ih =>
    have he : (p-1)/q ≤ p := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    simp only [avoids,Bool.and_eq_true,decide_eq_true_eq,Ne,power_one hp he,ih,
      List.forall_mem_cons]

theorem avoids_cost {n p a : ℕ} (hp : 1 < p) (hn : p ≤ n) (ha : a < p)
    {ds : List ℕ} (hd : ∀ q ∈ ds, q ≤ n) :
    (avoids n p a ds).cost ≤ (1 + ds.length*(bits p+2))*tick (n*n) := by
  have hu := tick_mono (Nat.le_mul_of_pos_left n (show 0 < n by omega))
  induction ds with
  | nil => simpa [avoids] using hu
  | cons q qs ih =>
    have hq := hd q List.mem_cons_self
    have hi := ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
    simp only [avoids,max_eq_left hq,List.length_cons]
    exact (Nat.add_le_add (Nat.add_le_add (power_cost hp hn ha _) hi) hu).trans
      (le_of_eq (by ring))

def test (n p : ℕ) (ds : List ℕ) (a : ℕ) : Run Bool :=
  let u := power n p a (p-1)
  let v := avoids n p a ds
  ⟨decide (u.val = 1) && v.val, u.cost + v.cost + tick (max n a)⟩

theorem test_spec {n p : ℕ} (hp : 1 < p) (hn : p ≤ n) (a : ℕ) :
    (test n p (factors n p (sieve n).val).val a).val = true ↔
      (a : ZMod p)^(p-1) = 1 ∧ ∀ q : ℕ, q.Prime → q ∣ p-1 → (a : ZMod p)^((p-1)/q) ≠ 1 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,
    power_one hp (Nat.sub_le p 1),avoids_spec hp,factors_spec hp hn,and_imp]

theorem test_cost {n p a : ℕ} (hp : 1 < p) (hn : p ≤ n) (ha : a < p) :
    (test n p (factors n p (sieve n).val).val a).cost ≤ (bits p+2)^2*tick (n*n) := by
  have hu := tick_mono (Nat.le_mul_of_pos_left n (show 0 < n by omega))
  have hi := avoids_cost (n:=n) hp hn ha (ds:=(factors n p (sieve n).val).val) (by
    intro q hq
    have hd := ((factors_spec hp hn).mp hq).2
    have := Nat.le_of_dvd (show 0 < p-1 by omega) hd
    omega)
  simp only [test,max_eq_left (ha.le.trans hn)]
  apply (Nat.add_le_add (Nat.add_le_add (power_cost hp hn ha _) hi) hu).trans
  rw [← Nat.add_mul, ← Nat.succ_mul]
  apply Nat.mul_le_mul_right
  have h := Nat.mul_le_mul_right (bits p+2) (factors_short hp hn)
  nlinarith only [h]

def generator (n p : ℕ) (a : Array Bool) : Run ℕ :=
  let ds := factors n p a
  let v := choose (n*n) p (test n p ds.val)
  ⟨v.val,ds.cost + v.cost + tick n⟩

theorem generator_ok {n p : ℕ} (hp : p.Prime) (hn : p ≤ n) :
    let g := (generator n p (sieve n).val).val
    g < p ∧ IsPrimitiveRoot (g : ZMod p) (p-1) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let f := test n p (factors n p (sieve n).val).val
  obtain ⟨x,hx⟩ := reverse_lucas_primality p hp
  have hex : ∃ i < p, (f i).val = true := by
    refine ⟨x.val, x.val_lt, (test_spec hp.one_lt hn x.val).mpr ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact hx
  obtain ⟨hg,ht⟩ := choose_ok (n:=n*n) hex
  obtain ⟨h₁,h₂⟩ := (test_spec hp.one_lt hn _).mp ht
  exact ⟨hg, IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_of_pow_and_pow_div_prime (Nat.sub_pos_of_lt hp.one_lt) h₁ h₂)⟩

theorem generator_cost {n p : ℕ} (hp : 1 < p) (hn : p ≤ n) :
    (generator n p (sieve n).val).cost ≤
      (4+p*((bits p+2)^2+3))*tick (n*n) := by
  have hnn := Nat.le_mul_of_pos_left n (show 0 < n by omega)
  have hf := (factors_cost (sieve n).val hn).trans (Nat.mul_le_mul_left _ (tick_mono hnn))
  have hc := choose_cost (n:=n*n) (t:=p) (c:=(bits p+2)^2)
    (by omega) (fun _ hi => test_cost hp hn hi)
  exact (Nat.add_le_add (Nat.add_le_add hf hc) (tick_mono hnn)).trans (le_of_eq (by ring))

end MinPlus.PrimeSetup
