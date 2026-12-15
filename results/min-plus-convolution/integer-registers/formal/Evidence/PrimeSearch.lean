import Evidence.PrimeSieve

/-! Bounded search on a metered predicate. Applied twice to the flag array:
select a modulus from a Bertrand interval, then collect the distinct prime
divisors of the group order. Existence theorems only justify success of
the scans. They never produce executable data. -/

namespace MinPlus.PrimeSetup
open RealT4

def collect (n : ℕ) (f : ℕ → Run Bool) : ℕ → Run (List ℕ)
  | 0 => ⟨[], tick n⟩
  | t+1 =>
    let u := collect n f t
    let v := f t
    ⟨if v.val then t :: u.val else u.val, u.cost + v.cost + tick (max n t)⟩

theorem mem_collect (n t i : ℕ) (f : ℕ → Run Bool) :
    i ∈ (collect n f t).val ↔ i < t ∧ (f i).val = true := by
  induction t with
  | zero => simp [collect]
  | succ t ih =>
    simp only [collect]
    split
    · rw [List.mem_cons,ih]
      by_cases e : i=t
      · subst i; simp_all
      · rw [or_iff_right e, show (i < t+1) = (i < t) by exact propext (by omega)]
    · rw [ih]
      by_cases e : i=t
      · subst i; simp_all
      · rw [show (i < t+1) = (i < t) by exact propext (by omega)]

theorem collect_nodup (n t : ℕ) (f : ℕ → Run Bool) : (collect n f t).val.Nodup := by
  induction t with
  | zero => simp [collect]
  | succ t ih =>
    simp only [collect]
    split
    · exact List.nodup_cons.mpr ⟨fun h => (lt_irrefl t) ((mem_collect _ _ _ _).mp h).1,ih⟩
    · exact ih

theorem collect_cost {n t c : ℕ} {f : ℕ → Run Bool}
    (ht : t ≤ n+1) (hf : ∀ i < t, (f i).cost ≤ c*tick n) :
    (collect n f t).cost ≤ (1+t*(c+1))*tick n := by
  induction t with
  | zero => simp [collect]
  | succ t ih =>
    have h : t ≤ n := by omega
    have q := ih (by omega) (fun i hi => hf i (by omega))
    simp only [collect,max_eq_left h]
    apply (Nat.add_le_add_right (Nat.add_le_add q (hf t (by omega))) (tick n)).trans
    exact le_of_eq (by ring)

def choose (n t : ℕ) (f : ℕ → Run Bool) : Run ℕ :=
  let a := collect n f t
  ⟨a.val.headD 0, a.cost + tick n⟩

theorem choose_ok {n t : ℕ} {f : ℕ → Run Bool}
    (h : ∃ i < t, (f i).val = true) :
    (choose n t f).val < t ∧ (f (choose n t f).val).val = true := by
  obtain ⟨i,hi,he⟩ := h
  have hx := (mem_collect n t i f).mpr ⟨hi,he⟩
  apply (mem_collect n t _ f).mp
  unfold choose
  dsimp only
  cases hq : (collect n f t).val with
  | nil => rw [hq] at hx; contradiction
  | cons j l => exact List.mem_cons_self

theorem choose_cost {n t c : ℕ} {f : ℕ → Run Bool}
    (ht : t ≤ n+1) (hf : ∀ i < t, (f i).cost ≤ c*tick n) :
    (choose n t f).cost ≤ (2+t*(c+1))*tick n := by
  have h := Nat.add_le_add_right (collect_cost ht hf) (tick n)
  exact h.trans (by exact le_of_eq (by ring))

def inInterval (n m : ℕ) (a : Array Bool) (i : ℕ) : Run Bool :=
  ⟨decide (m < i ∧ a[i]? = some false),tick n⟩

def modulus (n m : ℕ) (a : Array Bool) := choose n (n+1) (inInterval n m a)

theorem modulus_ok {n m : ℕ} (hm : 2 ≤ m) (hn : n=2*m) :
    let p := (modulus n m (sieve n).val).val
    p.Prime ∧ m < p ∧ p ≤ n := by
  obtain ⟨q,hq,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hq' : q ≤ n := by omega
  have h : ∃ i < n+1, (inInterval n m (sieve n).val i).val = true :=
    ⟨q,by omega,decide_eq_true ⟨h₁,(sieve_flag (by omega) hq').mpr hq⟩⟩
  let p := (modulus n m (sieve n).val).val
  have hp : p < n+1 ∧ (inInterval n m (sieve n).val p).val = true := choose_ok h
  have hf : m < p ∧ (sieve n).val[p]? = some false := of_decide_eq_true hp.2
  exact ⟨(sieve_flag (by omega) (show p ≤ n by omega)).mp hf.2,hf.1,by change p ≤ n; omega⟩

theorem modulus_cost (n m : ℕ) (a : Array Bool) :
    (modulus n m a).cost ≤ (2+(n+1)*2)*tick n :=
  choose_cost (c:=1) le_rfl (fun _ _ => by simp [inInterval])

def divides (n s : ℕ) (a : Array Bool) (q : ℕ) : Run Bool :=
  ⟨decide (2 ≤ q ∧ a[q]? = some false ∧ s%q = 0),tick n⟩

def factors (n p : ℕ) (a : Array Bool) := collect n (divides n (p-1) a) p

theorem factors_spec {n p q : ℕ} (hp : 1 < p) (hn : p ≤ n) :
    q ∈ (factors n p (sieve n).val).val ↔ q.Prime ∧ q ∣ p-1 := by
  simp only [factors,mem_collect,divides,decide_eq_true_eq,← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h,hl,hf,hd⟩
    exact ⟨(sieve_flag hl (by omega)).mp hf,hd⟩
  · rintro ⟨hq,hd⟩
    have l := Nat.le_of_dvd (by omega : 0 < p-1) hd
    exact ⟨by omega,hq.two_le,(sieve_flag hq.two_le (by omega)).mpr hq,hd⟩

theorem factors_short {n p : ℕ} (hp : 1 < p) (hn : p ≤ n) :
    (factors n p (sieve n).val).val.length ≤ bits p := by
  let s := p-1
  have hs : 0 < s := by unfold s; omega
  have ident : (factors n p (sieve n).val).val.toFinset = s.primeFactors := by
    ext q
    rw [List.mem_toFinset, factors_spec hp hn, Nat.mem_primeFactors_of_ne_zero hs.ne']
  have l : 2 ^ s.primeFactors.card ≤ s := by
    calc
      _ = ∏ _i ∈ s.primeFactors, 2 := by simp
      _ ≤ ∏ i ∈ s.primeFactors, i :=
        Finset.prod_le_prod fun _ hi => (Nat.prime_of_mem_primeFactors hi).two_le
      _ ≤ s := Nat.le_of_dvd hs (Nat.prod_primeFactors_dvd s)
  rw [← List.toFinset_card_of_nodup (show (factors n p (sieve n).val).val.Nodup from
    collect_nodup _ _ _),ident]
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (l.trans_lt ((Nat.sub_le p 1).trans_lt (fits_bits p)))).le

theorem factors_cost {n p : ℕ} (a : Array Bool) (hn : p ≤ n) :
    (factors n p a).cost ≤ (1+p*2)*tick n :=
  collect_cost (c:=1) (by omega) (fun _ _ => by simp [divides])

end MinPlus.PrimeSetup
