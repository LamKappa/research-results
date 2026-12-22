import RP.Exchange.Incidence
namespace Exchange
open Finset
open scoped Classical
noncomputable section

variable {d b m : ℕ}

theorem union_size {A B : Type} [DecidableEq B] (s : Finset A)
    (f : A → Finset B) (p q : ℕ)
    (h : ∀ x ∈ s, (f x).card * p ≤ q) :
    (s.biUnion f).card * p ≤ s.card*q := by
  apply (Nat.mul_le_mul_right p card_biUnion_le).trans
  rw [sum_mul]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul,Nat.cast_id])

def bad (d b m k : ℕ) : Finset (Draw d b) :=
  (univ.powersetCard k).biUnion fun J =>
    (univ.powersetCard (target d m k)).biUnion (hits J)

theorem bad_bound {k : ℕ} (hd : 4 ≤ d) (hm : 0 < m) (hk : 0 < k)
    (hc : scale d m * k ≤ b) :
    (bad d b m k).card * 2^k ≤ Fintype.card (Draw d b) := by
  let t := target d m k
  let Ω := Fintype.card (Draw d b)
  obtain ⟨hkt,hq,hh,hs,_⟩ := small_indices hd hm hk hc
  have h : (bad d b m k).card * b^(d*k) ≤
      (2*d*b).choose k * ((d*b).choose t * (Ω*(2*(d*k))^(d*k))) := by
    have hj : (2*d*b).choose k = ((univ : Finset (Hub d b)).powersetCard k).card := by
      rw [card_powersetCard,card_univ,hub_size]
    have ht : (d*b).choose t = ((univ : Finset (Arm d b)).powersetCard t).card := by
      rw [card_powersetCard,card_univ,arm_size]
    rw [hj,ht]
    apply union_size
    intro J hJ
    apply union_size
    intro T hT
    have hj' := (mem_powersetCard.mp hJ).2
    have ht' : T.card = t := (mem_powersetCard.mp hT).2
    have hr := hits_count J T (by omega)
    rw [hj',ht'] at hr
    exact hr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 2 (show t ≤ d*k by unfold t;omega)) _))
  have hn := numerical_bound (by omega : 0 < d) hk hkt hq hh hc
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b^(d*k) from pow_pos (by omega) _)
  calc
    _ = (bad d b m k).card * b^(d*k) * 2^k := Nat.mul_right_comm ..
    _ ≤ (2*d*b).choose k * ((d*b).choose t * (Ω*(2*(d*k))^(d*k))) * 2^k :=
      Nat.mul_le_mul_right _ h
    _ = Ω * (2^k * (2*d*b).choose k * (d*b).choose t * (2*(d*k))^(d*k)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left Ω hn

theorem geometric {X : Type} [Fintype X] [DecidableEq X] (ev : ℕ → Finset X)
    (n : ℕ) (h : ∀ k, 0 < k → k ≤ n → (ev k).card*2^k ≤ Fintype.card X) :
    ((range n).biUnion fun i => ev (i+1)).card * 2^n + Fintype.card X ≤
      Fintype.card X * 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun k hk hkn => h k hk (by omega))
    rw [range_add_one,biUnion_insert]
    apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_union_le ..)) _).trans
    rw [Nat.add_mul]
    have hu := h (n+1) (by omega) le_rfl
    rw [pow_succ] at hu ⊢
    linarith only [ih,hu]

def Expands (π : Draw d b) (m s : ℕ) : Prop :=
  ∀ J : Finset (Hub d b), J.card ≤ s →
    d*J.card ≤ (neighbors π J).card + J.card + J.card / (4*m)

theorem expansion {s : ℕ} (hd : 4 ≤ d) (hm : 0 < m) (hb : scale d m * s ≤ b) :
    ∃ π : Draw d b, Expands π m s := by
  let lost := (range s).biUnion fun i => bad d b m (i+1)
  have ex : ∃ π : Draw d b, π ∉ lost := by
    by_contra! h
    have he : lost = univ := eq_univ_iff_forall.mpr h
    have hc := geometric (bad d b m) s (fun k hk hks =>
      bad_bound hd hm hk ((Nat.mul_le_mul_left _ hks).trans hb))
    change lost.card * 2^s + _ ≤ _ at hc
    rw [he,card_univ] at hc
    exact (Nat.lt_add_of_pos_right (Fintype.card_pos (α:=Draw d b))).not_ge hc
  obtain ⟨π,hπ⟩ := ex
  refine ⟨π, fun J hj => ?_⟩
  by_cases hz : J.card = 0
  · simp [hz]
  have hk : 0 < J.card := by omega
  have hsi := small_indices hd hm hk ((Nat.mul_le_mul_left _ hj).trans hb)
  have ht : target d m J.card < (neighbors π J).card := by
    by_contra! h
    have hu : target d m J.card ≤ (univ : Finset (Arm d b)).card := by
      rw [card_univ,arm_size]
      exact hsi.2.2.2.2
    obtain ⟨T,hT,ht₁,ht₂⟩ := exists_subsuperset_card_eq (subset_univ _) h hu
    apply hπ
    apply mem_biUnion.mpr
    refine ⟨J.card - 1, mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hk]
    exact mem_biUnion.mpr ⟨J,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
      mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨ht₁,ht₂⟩,hits_of_subset hT⟩⟩
  have := hsi.2.1
  unfold excess at this
  omega

end
end Exchange
