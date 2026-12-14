import ST.Price
/-! A local property on bounded, routed, distinct-leaf trees implies
the exact uncapped partition estimate for a *specified* physical output. -/
namespace ST
open KSum Physical Normalize

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {T : Finset V} {S : Finset (V × V)}
    {w : V × V → ℝ} {c : E → ℝ} {r fee B : ℝ} {h : ℕ}

def StopPrice (G : Network V E) (T : Finset V) (c : E → ℝ)
    (S : Finset (V × V)) (w : V × V → ℝ) (fee r : ℝ) (h : ℕ) : Prop :=
  ∀ t : BTree V, t.Routed (Route G c) → t.height ≤ h → t.labels.Nodup →
    t.labels.toFinset ⊆ T → 2 ≤ t.labels.toFinset.card →
    ∃ A : Finset (V × V), inside A t.labels.toFinset ∧
      spans (pairs V) A t.labels.toFinset ∧ A.card = t.labels.toFinset.card-1 ∧
      ∀ D ⊆ S, Disjoint (S \ D) A → Forest (pairs V) ((S \ D) ∪ A) →
        ((S \ D) ∪ A).card = S.card → D.card = A.card →
        ∑ j ∈ D, w j ≤ r * t.cost + fee

omit [DecidableEq V] in
theorem positive_price (D : Finset (V × V)) (hne : 1 ≤ D.card)
    (hn : 0 ≤ fee) (pos : ∀ j ∈ D, 0 < shifted w fee j) :
    (∑ j ∈ D, shifted w fee j) + fee ≤ ∑ j ∈ D, w j := by
  have eq : (∑ j ∈ D, shifted w fee j) = (∑ j ∈ D, w j) - D.card * fee := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have gj := pos j hj
    unfold shifted at *
    exact max_eq_left ((lt_max_iff.mp gj).resolve_right (lt_irrefl _)).le
  rw [eq]
  have ge : (1:ℝ) ≤ D.card := by exact_mod_cast hne
  linarith [le_mul_of_one_le_left hn ge]

theorem small_price (hp : ∀ e, 0 ≤ c e) (pos : 0 ≤ r) (fn : 0 ≤ fee)
    (hf : Forest (pairs V) S) (en : inside S T) (size : S.card = T.card-1)
    (stop : StopPrice G T c S w fee r h)
    (t : BTree V) (good : t.Routed (Route G c)) (depth : t.height ≤ h)
    (sub : t.labels.toFinset ⊆ T) :
    let p := shifted w fee
    charge T 1 (S.image p) (cut S p) (width (S.image p)) t.labels.toFinset ≤ r * t.cost := by
  intro p
  obtain ⟨δ,hd,gap⟩ := floor_gap S p
  obtain ⟨R,rep⟩ := representatives_exist (pairs V) (light S p δ) t.labels.toFinset
  rw [reps_charge rep gap (fun _ _ => le_max_right ..)]
  by_cases small : R.card ≤ 1
  · have zero (x) : contribution T 1 (cut S p x) R = 0 := by
      have hle : parts R (cut S p x) ≤ 1 := Finset.card_image_le.trans small
      rw [contribution,Nat.sub_eq_zero_of_le hle,min_eq_right (Nat.zero_le _)]
    simpa only [charge,zero,Nat.cast_zero,mul_zero,Finset.sum_const_zero] using
      (show (0:ℝ) ≤ r*t.cost from mul_nonneg pos (tree_cost hp good))
  obtain ⟨u,d,path,gu,le,dep,nd,eq⟩ :=
    select_leaves hp t good R (Finset.card_pos.mp (by omega)) rep.subset
  have gR : 2 ≤ u.labels.toFinset.card := by rw [eq]; omega
  obtain ⟨A,ia,ha,ca,st⟩ := stop u gu (dep.trans depth) nd (eq.symm ▸ rep.subset.trans sub) gR
  rw [eq] at ia ha ca
  have ins := insert_reps (rep.subset.trans sub) (Finset.card_pos.mp (by omega))
    hf en size p δ hd (rep_inj rep (Finset.Subset.refl R)) A ia ha ca
  obtain ⟨D,hD,dis,acy,count,card,heavy,pay⟩ := ins
  have fine := positive_price D (by omega) fn heavy
  have cheap : u.cost ≤ t.cost := (le_add_of_nonneg_left (route_nonneg hp path)).trans le
  rw [pay]
  exact (le_of_add_le_add_right (fine.trans (st D hD dis acy count card))).trans
    (mul_le_mul_of_nonneg_left cheap pos)

theorem prices_to_columns [Fintype E] (hp : ∀ e, 0 ≤ c e) (pos : 0 ≤ r) (fn : 0 ≤ fee)
    (hf : Forest (pairs V) S) (en : inside S T) (size : S.card = T.card-1)
    (stop : StopPrice G T c S w fee r h) (hh : 0 < h) :
    let p := shifted w fee
    ∀ K ∈ columns G T, charge T 1 (S.image p) (cut S p) (width (S.image p)) K ≤
      r * (1+1/(h:ℝ)) * columnCost G c K := by
  intro p
  refine extend_columns G c hp T 1 h hh (S.image p) (cut S p) (width (S.image p))
    ?_ r pos (small_price hp pos fn hf en size stop)
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact width_nonneg _ (le_max_right ..)

/-- No integral LP, strong duality, or positive lower bound on OPT is needed. -/
theorem prices_to_lp [Fintype E] (hp : ∀ e, 0 ≤ c e) (pos : 0 ≤ r) (fn : 0 ≤ fee)
    (hf : Forest (pairs V) S) (en : inside S T) (size : S.card = T.card-1)
    (stop : StopPrice G T c S w fee r h) (hh : 0 < h)
    (budget : B ≤ ∑ j ∈ S, w j) (feasible : ∃ F, Forest G F ∧ Quota G F T 1) :
    B - S.card * fee ≤ r * (1+1/(h:ℝ)) * lp G T 1 c := by
  let p := shifted w fee
  let I := S.image p
  have paid := prices_to_columns hp pos fn hf en size stop hh
  have all (x : Finset V → ℝ) (hx : primal G T 1 x) :
      B - S.card*fee ≤ r * (1+1/(h:ℝ)) * objective G T c x := by
    calc
      _ ≤ ∑ j ∈ S, p j := (sub_le_sub budget le_rfl).trans (lower_total w fee S)
      _ = ∑ i ∈ I, width I i * (demand T 1 (cut S p i) : ℝ) :=
        (demand_total T 1 S p hf en size).symm
      _ ≤ ∑ i ∈ I, width I i * ∑ K ∈ columns G T,
          x K * (contribution T 1 (cut S p i) K : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
        exact mul_le_mul_of_nonneg_left (hx.2 _) (width_nonneg _ (le_max_right ..))
      _ = ∑ K ∈ columns G T, x K * charge T 1 I (cut S p) (width I) K := by
        simp only [Finset.mul_sum,charge]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm .. 
      _ ≤ ∑ K ∈ columns G T, x K * (r * (1+1/(h:ℝ)) * columnCost G c K) :=
        Finset.sum_le_sum fun K hK => mul_le_mul_of_nonneg_left (paid _ hK) (hx.1 _ hK)
      _ = r * (1+1/(h:ℝ)) * objective G T c x := by
        rw [KSum.objective,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  obtain ⟨x,hx,e⟩ := (lp_minimum G T 1 c hp feasible).1
  exact (all x hx).trans_eq (congrArg (r*(1+1/(h:ℝ)) * ·) e)
end ST

namespace ST
open KSum Physical
noncomputable def baseRate := Real.log 4 - 1306/1000000
noncomputable def tolerance (b : ℝ) (m : ℕ) := b / 1000000 / m
theorem baseRate_pos : 0 < baseRate := by
  unfold baseRate
  linarith [log4_enclosure.1]

theorem finish_at_stop {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Network V E} {T : Finset V} {S : Finset (V × V)}
    {w : V × V → ℝ} {c : E → ℝ} {B : ℝ} {F : Finset E}
    (hp : ∀ e, 0 ≤ c e) (many : 2 ≤ T.card)
    (hf : Forest (pairs V) S) (en : inside S T) (size : S.card = T.card-1)
    (stop : StopPrice G T c S w (tolerance B S.card) baseRate 1000000)
    (budget : B ≤ ∑ j ∈ S, w j) (out : Tree G T F) (low : bill c F ≤ B) :
    Guaranteed G T c F := by
  have bn : 0 ≤ B := (show 0 ≤ bill c F from Finset.sum_nonneg fun i _ => hp i).trans low
  have nt := Finset.card_pos.mp (show 0 < T.card by omega)
  have feas : ∃ X, Forest G X ∧ Quota G X T 1 :=
    ⟨F,out.2.1,(quota_one nt).mpr out.1⟩
  have fn : 0 ≤ tolerance B S.card := by unfold tolerance; positivity
  have z := prices_to_lp hp baseRate_pos.le fn hf en size stop (by decide) budget feas
  have n0 : (S.card:ℝ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  rw [tolerance,mul_div_cancel₀ _ n0] at z
  refine finalize hp out (low.trans ?_)
  change B ≤ (baseRate * (1+1/1000000) / (1-1/1000000))*lp G T 1 c
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<1-1/1000000)).mpr
  norm_num at z ⊢
  linarith

end ST
