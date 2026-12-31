import DD.Late.Pairs
import DD.Early.Adjacent
/-! More contacts can be used without asserting independence. In the
three- and four-contact estimates each actual pair is debited once. -/
namespace DD.Late
open Price Clock Budget Finset
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {B : Finset V} {a b c d : V} {t : ℝ}

theorem co_pos (h : a ∈ A.U) (k : b ∈ A.U) (ht : 0 ≤ t) :
    0 ≤ A.co a b t := by
  rw [World.co_eq h k]
  exact excess_nn A.rates.toCover ht h k

theorem defect {n : ℕ} (h : a ∈ A.U) (ht : 0 ≤ t) (sub : B ⊆ A.U)
    {e : ℝ} (e0 : 0 ≤ e) (p : reachCap n t - e ≤ visits A B t) :
    reachCap (n+1) t - (e+ ∑ j ∈ B, A.co a j t) ≤ visits A (insert a B) t := by
  rw [see,reachCap] at p
  rw [see,reachCap,pow_succ]
  have eq : ∑ j ∈ B, A.co a j t = ∑ j ∈ B, excess A.J A.G A.x t a j :=
    sum_congr rfl fun j hj => World.co_eq h (sub hj) t
  have s := clear_step A.rates.toCover ht h sub
  change A.mean t (clear (insert a B)) ≤ q t*A.mean t (clear B) + _ at s
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right p (q_pos ht),
    mul_le_mul_of_nonneg_right (q_hi t) e0,s]

theorem pair_row (h : a ∈ A.U) (k : b ∈ A.U) (r : c ∈ A.U) (ht : 0 ≤ t) :
    reachCap 3 t - (A.co a b t+A.co a c t+A.co b c t) ≤ visits A {a,b,c} t := by
  have m := defect h ht (B:={b,c}) (by simp [insert_subset_iff,k,r])
    (co_pos k r ht) (pair_visits k r t).ge
  have q : (∑ i ∈ ({b,c} : Finset V), A.co a i t) ≤ A.co a b t + A.co a c t := by
    by_cases e : b=c
    · simp [e,co_pos h r ht]
    · simp [e]
  norm_num only at m;linarith

theorem four_row (h : a ∈ A.U) (k : b ∈ A.U) (r : c ∈ A.U) (s : d ∈ A.U) (ht : 0 ≤ t) :
    reachCap 4 t - (A.co a b t+A.co c d t+A.co a c t+A.co b d t+A.co a d t+A.co b c t) ≤
    visits A {a,b,c,d} t := by
  have e := add_nonneg (add_nonneg (co_pos k r ht) (co_pos k s ht)) (co_pos r s ht)
  have g := defect h ht (B:={b,c,d}) (by simp [insert_subset_iff,k,r,s]) e (pair_row k r s ht)
  have v1 := co_pos h k ht
  have v2 := co_pos h r ht
  have q : (∑ i ∈ ({b,c,d} : Finset V), A.co a i t) ≤
      A.co a b t + A.co a c t + A.co a d t := by
    have I (i : V) (S : Finset V) (h0 : 0 ≤ A.co a i t) :
        (∑ j ∈ insert i S, A.co a j t) ≤ A.co a i t + ∑ j ∈ S, A.co a j t := by
      by_cases e : i ∈ S
      · rw [insert_eq_of_mem e];exact le_add_of_nonneg_left h0
      · rw [sum_insert e]
    have x := I b {c,d} v1
    have y := I c {d} v2
    rw [sum_singleton] at y
    linarith
  norm_num only at g;linarith

theorem guarantee {k n : ℕ} {T : Finset V} {R : ℝ → ℝ}
    (hk : n ≤ k) (sub : T ⊆ B) (ne : T.Nonempty)
    (pay : ∀ t, 0 ≤ t → reachCap n t - R t ≤ visits A T t)
    (nn : ∀ t, 0 ≤ t → 0 ≤ R t) {K : ℝ} (up : ∀ t, 0 ≤ t → R t ≤ K) :
    pv 0 (reachCap n) - δ - pv 0 R ≤ more A 0 k B := by
  rw [more,ite_eq_left (ne.mono sub),pv_p0,outlook]
  suffices pv 0 (reachCap n) - pv 0 R ≤ pv 0 (capped A k B) by linarith
  rw [←Lin.sub]
  refine pv_mono (c:=1+K) _ (fun t h => ?_) ?_
  · have r := ptime h
    exact le_min ((sub_le_self _ (nn t r)).trans (cap_mono hk r))
      ((pay t r).trans (visit_le _ r sub))
  · intro t h
    have r := ptime h
    linarith [(capped_unit A B k r).2,(cap_bounds n r).1,up t r]

theorem co_le (h : a ∈ A.U) (k : b ∈ A.U) (ht : 0 ≤ t) :
    A.co a b t ≤ 1 := by
  obtain ⟨r,u⟩ := pair_bounds A.rates.toCover h k
  exact (coin_high r u ht).2.trans
    ((mul_le_of_le_one_right (p_pos t).le (q_hi t)).trans (p_le ht))

theorem pv_co (A : World V ι) (a b : V) : pv 0 (A.co a b) = A.hold a b := pv0 _

theorem three_pay (h : a ∈ A.U) (k : b ∈ A.U) (r : c ∈ A.U)
    (sub : ({a,b,c} : Finset V) ⊆ B) :
    e+e₃-(A.hold a b+A.hold a c+A.hold b c) ≤ more A 0 4 B := by
  have g := guarantee (A:=A) (R:=fun t => A.co a b t+A.co a c t+A.co b c t)
    (K:=3) (by decide : 3≤4) sub (insert_nonempty ..)
    (fun _ ht => pair_row h k r ht)
    (fun _ ht => add_nonneg (add_nonneg (co_pos h k ht) (co_pos h r ht)) (co_pos k r ht))
    (fun t ht => by linarith [co_le h k ht,co_le h r ht,co_le k r ht])
  simp only [Lin.add,pv_co] at g
  rw [show (3:ℕ)=1+1+1 from rfl,shift_cap,shift_cap,
    show reachCap 1 = p from funext cap_one,pv_p0,pv_p1,pv_p2] at g
  linarith

theorem four_pay (h : a ∈ A.U) (k : b ∈ A.U) (r : c ∈ A.U) (s : d ∈ A.U)
    (sub : ({a,b,c,d} : Finset V) ⊆ B) :
    e+e₃+e₄-Early.cross A a b c d ≤ more A 0 4 B := by
  have g := guarantee (A:=A)
    (R:=fun t => A.co a b t+A.co c d t+A.co a c t+A.co b d t+A.co a d t+A.co b c t)
    (K:=6) (by decide : 4≤4) sub (insert_nonempty ..) (fun _ ht => four_row h k r s ht)
    (fun _ ht => by linarith [co_pos h k ht,co_pos r s ht,co_pos h r ht,co_pos k s ht,co_pos h s ht,co_pos k r ht])
    (fun _ ht => by linarith [co_le h k ht,co_le r s ht,co_le h r ht,co_le k s ht,co_le h s ht,co_le k r ht])
  simp only [Lin.add,pv_co] at g
  rw [show (4:ℕ)=1+1+1+1 from rfl,shift_cap,shift_cap,shift_cap,
    show reachCap 1 = p from funext cap_one,pv_p0,pv_p1,pv_p2,pv_p3] at g
  unfold Early.cross;linarith
end
end DD.Late
