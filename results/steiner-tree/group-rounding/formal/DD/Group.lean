import DD.Constants
import DD.Purchase
import DD.Realize
import DD.Comparison
import DD.Bounds

/-! The exact uniform comparison to prove, and the bridge to actual
per-group optimum purchases, for *each* feasible vector. -/
namespace DD
open KSum Physical Normalize Clock Finset
noncomputable section

namespace Twig
variable {V I : Type} [DecidableEq V]
def price (R : ℝ) (t : BTree V) (w : ℝ) (A : Finset V) := ask R A t w

/-- Constraints are local to the leaf set. Clocks can include labels
outside the comparison. No subset is exempted by a rank assumption. -/
structure Rates (J : Finset I) (body : I → Finset V) (x : I → ℝ)
    (A : Finset V) : Prop extends Cover J body x A where
  rows : ∀ B ⊆ A, B.Nonempty → 2 ≤ mu J body x B + sigma J body x B

def Comparison : Prop :=
  ∀ {V I : Type} [DecidableEq V] (J : Finset I) (body : I → Finset V) (x : I → ℝ)
    (t : BTree V) (w R : ℝ), t.labels.Nodup → t.Nonneg → 0 ≤ w → t.cost + w < R →
     Rates J body x (labels t) →
      value J body x (price R t w) (labels t) ≤ beta * (t.cost + w)

theorem integral_form (bound : Comparison) {J : Finset I} {body : I → Finset V}
    {x : I → ℝ} {t : BTree V} {w R : ℝ} (nd : t.labels.Nodup) (nt : t.Nonneg)
    (hw : 0 ≤ w) (large : t.cost+w < R) (rates : Rates J body x (labels t)) :
    ∃ y ≤ beta * (t.cost+w),
      Tail 0 (fun u => avg J body x u (labels t) (price R t w)) y := by
  refine ⟨_,bound J body x t w R nd nt hw large rates,?_⟩
  exact integration rates.toCover (Subset.refl _)
    (ask_empty ((add_nonneg (cost_nonneg nt) hw).trans large.le) nt hw)

end Twig

variable {V E I : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {r : V} {U : Finset V} {J : Finset I}
    {body : I → Finset V} {pay : I → Finset V → Finset E}
    {c : E → ℝ} {x : I → ℝ} {k : ℕ}

theorem routed_price {t : BTree V} {w R : ℝ}
    (hc : ∀ e, 0 ≤ c e) (ht : t.Nonneg) (hw : 0 ≤ w)
    (route : t.Routed (Route G c)) (stem : Route G c r t.root w) (big : t.cost+w < R)
    {A : Finset V} (sub : A ⊆ Twig.labels t) :
    ∃ F, Serves G r (Twig.labels t) A F ∧ bill c F ≤ Twig.price R t w A := by
  have d := (Twig.real hc ((add_nonneg (Twig.cost_nonneg ht) hw).trans_lt big)
    ht route A).edge stem hc hw
  have a := d.opened ((Twig.ask_le R A t w).trans_lt big)
  rw [inter_eq_right.mpr sub] at a
  obtain ⟨F,hf,p⟩ := a
  exact ⟨F,p,hf⟩

def BestBuy (G : Network V E) (r : V) (c : E → ℝ) (B A : Finset V) (F : Finset E) :=
  Serves G r B A F ∧ ∀ Q, Serves G r B A Q → bill c F ≤ bill c Q

def charge (c : E → ℝ) (pay : I → Finset V → Finset E) (i : I) (A : Finset V) :=
  bill c (pay i A)

omit [DecidableEq V] [DecidableEq E] in
theorem bill_nn (hc : ∀ e, 0 ≤ c e) (F : Finset E) : 0 ≤ bill c F :=
  sum_nonneg (fun i _ => hc i)

theorem charge_empty (hc : ∀ e, 0 ≤ c e) {i : I}
    (ok : BestBuy G r c (body i) ∅ (pay i ∅)) : charge c pay i ∅ = 0 :=
  le_antisymm (by simpa [bill,charge] using ok.2 ∅ (by simp [Serves])) (bill_nn hc _)

theorem normalize {T : Finset V} {F : Finset E}
    (hc : ∀ e, 0 ≤ c e) (ne : T.Nonempty) (sp : spans G F (insert r T)) :
    ∃ (t : BTree V) (w : ℝ), t.Nonneg ∧ 0 ≤ w ∧
      Route G c r t.root w ∧ t.Routed (Route G c) ∧ t.cost+w ≤ bill c F ∧
      t.labels.Nodup ∧ Twig.labels t = T := by
  obtain ⟨A,sub,fr,iffR⟩ := forest_spanning G F
  have p (v) (hv : v ∈ T) : Reach G A r v :=
    (iffR ..).mpr (sp r (mem_insert_self ..) v (mem_insert_of_mem hv))
  obtain ⟨a,ha⟩ := ne
  obtain ⟨t,w,ht,hw,s,q,le,nd,e⟩ :=
    rooted_normalization G c hc T A r fr ⟨a,ha,p a ha⟩
  refine ⟨t,w,ht,hw,s,q,?_,nd,?_⟩
  · rw [add_comm]
    exact le.trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hc i))
  · ext i
    rw [Twig.labels,List.mem_toFinset,e]
    exact ⟨And.left,fun mi => ⟨mi,p i mi⟩⟩

theorem group_bound (h : Valid J body x U k) (hc : ∀ e, 0 ≤ c e)
    (estimate : Twig.Comparison) {i : I} (hi : i ∈ J)
    (ok : ∀ A ⊆ body i, BestBuy G r c (body i) A (pay i A))
    {B : Finset E} (sp : spans G B (insert r (body i))) :
    value J body x (charge c pay i) (body i) ≤ beta * bill c B := by
  by_cases ne : (body i).Nonempty
  · obtain ⟨t,w,ht,hw,s,q,le,nd,e⟩ := normalize hc ne sp
    have big : t.cost+w < t.cost+w+1 := lt_add_one _
    have rates : Twig.Rates J body x (Twig.labels t) := by
      rw [e]
      exact ⟨⟨h.nonneg,fun _ hv => h.full _ (h.inU i hi hv)⟩,fun _ sub a =>
        h.rows _ (sub.trans (h.inU i hi)) a ((card_le_card sub).trans (h.rank i hi))⟩
    have comp := estimate J body x t w _ nd ht hw big rates
    rw [e] at comp
    refine le_trans ?_ (comp.trans (mul_le_mul_of_nonneg_left le beta_pos.le))
    refine value_mono h.toCover (h.inU i hi) (charge_empty hc (ok _ (empty_subset _)))
      (Twig.ask_empty ((add_nonneg (Twig.cost_nonneg ht) hw).trans big.le) ht hw) ?_
    intro A sub
    obtain ⟨F,hf,fees⟩ := routed_price hc ht hw q s big (e.symm ▸ sub)
    rw [e] at hf
    exact ((ok A sub).2 F hf).trans fees
  rw [not_nonempty_iff_eq_empty.mp ne,value_empty]
  exact mul_nonneg beta_pos.le (bill_nn hc _)

end
end DD
