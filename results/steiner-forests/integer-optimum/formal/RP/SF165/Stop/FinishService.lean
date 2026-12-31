import RP.SF165.Stop.Service
import RP.SF165.Stop.Family

/-! Convert incremental comparisons into the actual public ceiling for
the unit-cover search. The subtraction uses old *original* peaks. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] {p q : V → ℚ} {x y : V}


namespace Domain
variable {d : Domain V E D} {s : State V E} {t : ℕ}
    {L : List (Contract V E)} {w : Contract V E}

open R65.Stop.NetCost

def stock (d : Domain V E D) := realIds V d.ids

def prior (s : State V E) : Finset (TrialID V E) := (∅ : Finset E).disjSum s.2.1

omit [QCode V] [Fintype V] in
theorem menu_closed (d : Domain V E D) (s : State V E) :
    prior s ∪ d.stock = d.menu s := by
  ext e
  cases e <;> simp [prior,stock,menu]

omit [QCode V] [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem prior_free (d : Domain V E D) (s : State V E) : d.net.bill (prior s) = 0 := by
  simp [bill,prior,net]

omit [QCode V] [Fintype V] in
theorem prior_walk (d : Domain V E D) (s : State V E) :
    d.g.jobGraph.walk s.2.1 x y → d.net.walk (prior s) x y := by
  intro hw
  apply d.net.walk_iff_cut.mpr
  exact fun _ h => d.g.jobGraph.walk_const hw (fun _ he => h _ (inr_mem_disjSum.mpr he))

theorem original_fee (hd : d.Ok) (s : State V E) {v : V → ℚ}
    (hn : ∀ x, 0 ≤ v x) (hc : ∀ x, v x ≤ d.p x) :
    NetCost.rent d.net (prior s) s.1.2 v ≤ d.high s := by
  apply NetCost.upper hn
  intro B hb hi
  have inj : Set.InjOn (d.who s) B := by
    intro x hx y hy he
    have h₁ := (Lead.leader_ok d.g.jobGraph s.2.1 d.p (hb hx)).2.1
    have h₂ := (Lead.leader_ok d.g.jobGraph s.2.1 d.p (hb hy)).2.1
    change d.who s x = d.who s y at he
    change d.g.jobGraph.walk _ x (d.who s x) at h₁
    rw [he] at h₁
    exact hi _ hx _ hy (d.prior_walk s (d.g.jobGraph.walk_trans h₁
      (d.g.jobGraph.walk_symm h₂)))
  have hs : B.image (d.who s) ⊆ d.roots s := image_mono _ hb
  exact sum_le_sum_of_injOn (d.who s) inj hs (fun x hx =>
    (hc _).trans ((Lead.leader_ok d.g.jobGraph s.2.1 d.p (hb hx)).2.2 _ (hb hx)
      (d.g.jobGraph.walk_self ..))) (fun _ _ _ => hd.nn _)

theorem finish_service (hd : d.Ok) (hs : d.Sound s)
    (hq : ∀ v, 0 ≤ q v) (hc : ∀ v, q v ≤ d.p v)
    {c : ℚ} (he : Service (d.shop t s) d.net d.stock s.1.2 q d.points c) :
    d.affordable s t c := by
  have hu := hd.shop_ok hs t
  obtain ⟨R,hR,hl,hb⟩ := he (prior s) s.1.2 (Subset.refl _)
  rw [union_eq_right.mpr hs.active] at hb
  have hf : prior s ∪ R ⊆ d.menu s := by
    rw [← menu_closed]
    exact union_subset_union (Subset.refl _) hR
  have hmix : mixed d.net (prior s) s.1.2 (d.shop t s).prize q (d.shop t s).weight ≤
      d.high s := by
    have h₁ := mul_le_mul_of_nonneg_left
      (original_fee hd s hd.nn (fun _ => le_rfl)) (sub_nonneg.mpr hu.high)
    have h₂ := mul_le_mul_of_nonneg_left (original_fee hd s hq hc) hu.low
    unfold mixed
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have h₃ := d.net.union_le (prior s) R
  rw [d.prior_free,zero_add] at h₃
  intro z hz
  refine le_trans (full_price hz hf hu.o hc hl) ?_
  exact (add_le_add h₃ le_rfl).trans (hb.trans ((add_le_add le_rfl hmix).trans_eq (add_comm ..)))

theorem finish_plain (hd : d.Ok) (hs : d.Sound s)
    {c : ℚ} (he : Allows d.net d.stock d.p s.1.2 d.points c) :
    d.affordable s t c :=
  finish_service hd hs hd.nn (fun _ => le_rfl) (he.service (m:=d.shop t s))

end Domain

end
end R65.Stop
