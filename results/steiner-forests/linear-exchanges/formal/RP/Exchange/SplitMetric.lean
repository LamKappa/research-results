import RP.Exchange.SplitCosts
namespace Exchange.Resolved
open Finset Chain
open scoped Classical
noncomputable section
variable {d b n : ℕ} (g : Diagram d b n) (m : ℕ)
def reachLimit (m n : ℕ) := 2*diameter m n+2

theorem home (p : Vtx g) :
    ∃ k, Trip (graph g) (weight g m) (first (owner g) p.1) p k ∧ k ≤ small g := by
  have h : ∀ v, ∀ j : Fin (width (owner g) v+2),
      Trip (graph g) (weight g m) (first (owner g) v) ⟨v,j⟩ j.val := by
    intro v j
    induction j using Fin.induction with
    | zero => exact .stay _
    | succ j ih =>
      have hp : Trip (graph g) (weight g m) ⟨v,j.castSucc⟩ ⟨v,j.succ⟩ 1 :=
        .edge (Sum.inr ⟨v,j⟩ : Arc g)
      exact ih.join hp
  refine ⟨p.2.val,h _ _,?_⟩
  have he := single_le_sum (s:=univ) (f:=fun v => width (owner g) v+1)
    (fun _ _ => Nat.zero_le _) (mem_univ p.1)
  have hw : small g = ∑ v,(width (owner g) v+1) := by
    rw [small,Fintype.card_sigma];simp only [Fintype.card_fin]
  rw [hw]
  exact (show p.2.val ≤ width (owner g) p.1+1 by omega).trans he

theorem trip_lift (hm : 4 ≤ m) {x y : Vertex d b n} {p : ℕ} (h : Trip g.graph (price m) x y p) :
    ∃ k, Trip (graph g) (weight g m) (first (owner g) x) (first (owner g) y) k ∧
      k ≤ multiplier g * (2*p) := by
  induction h with
  | stay => exact ⟨_,.stay _,Nat.zero_le _⟩
  | edge e =>
    obtain ⟨a,ha,hu⟩ := home g m (pin g e false)
    obtain ⟨b,hb,hv⟩ := home g m (pin g e true)
    have hx : Trip (graph g) (weight g m) (pin g e false) (pin g e true)
        (multiplier g * price m e) := .edge (Sum.inl e : Arc g)
    refine ⟨_,(ha.join hx).join hb.reverse,?_⟩
    have hs := Nat.le_mul_of_pos_right (multiplier g) (positive m hm e)
    have hsmall : 2*small g ≤ multiplier g := by unfold multiplier;omega
    nlinarith
  | reverse _ ih =>
    obtain ⟨a,ha,hh⟩ := ih
    exact ⟨_,ha.reverse,hh⟩
  | join _ _ ih hk =>
    obtain ⟨a,ha,hu⟩ := ih
    obtain ⟨b,hb,hv⟩ := hk
    exact ⟨_,ha.join hb,by nlinarith⟩

theorem metric_cap (hm : 4 ≤ m) (hd : 0 < d) :
    Bounded (graph g) (weight g m) (multiplier g * reachLimit m n) := by
  intro x y
  obtain ⟨a,ha,hu⟩ := home g m x
  obtain ⟨b,hb,hv⟩ := home g m y
  obtain ⟨c,hc,hcap⟩ := g.cap m hd x.1 y.1
  obtain ⟨p,hp,hq⟩ := trip_lift g m hm hc
  refine ⟨_,(ha.reverse.join hp).join hb,?_⟩
  unfold reachLimit
  have hh := Nat.mul_le_mul_left (multiplier g) hcap
  have hs : small g ≤ multiplier g := by unfold multiplier;omega
  nlinarith only [hu,hv,hq,hh,hs]

theorem metric_old (hm : 4 ≤ m) (hd : 2 ≤ d) {e : Arc g} (he : e ∈ basic g) :
    distance (graph g) (weight g m) ((graph g).ends e) = weight g m e := by
  apply (metric_cap g m hm (by omega)).direct
  intro S hs
  by_cases hh : e ∈ S
  · exact amount_one _ hh
  by_cases hx : added g S = ∅
  · have hsub : S ⊆ (augmentedTree g).erase e :=
      fun j hj => mem_erase.mpr ⟨fun h => hh (h ▸ hj), old_only _ hx hj⟩
    exact (acyclic _ he (larger _ hsub hs)).elim
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hx
  apply le_trans _ (positive_new _ m hx)
  cases e with
  | inr => exact Nat.mul_pos (unit_pos g) (Nat.succ_pos m)
  | inl p =>
    apply Nat.mul_le_mul_left
    rcases p with ⟨i,j|r|t⟩|x <;> simp [price,oldRate]
    split <;> omega

variable {m g} {s : ℕ} {ε : ℝ}
theorem backup_bound (w : Family ε m s g) :
    spent g m (backup g) ≤ multiplier g * extraCost m d b n := by
  apply (backup_cap ..).trans
  rw [extraCost,mul_add (multiplier g)]
  have hs : small g ≤ multiplier g := by unfold multiplier;omega
  have ht : 0 < b * unitArm m n :=
    Nat.mul_pos (w.size.trans_le w.large_b)
      (Nat.mul_pos (show 0 < m by have := w.weight;omega) (by omega))
  exact Nat.add_le_add_left (hs.trans (Nat.le_mul_of_pos_right _ ht)) _

theorem gap (w : Family ε m s g) (S : Finset (Arc g)) (hs : spent g m S ≤ spent g m (backup g)) :
    (2-ε)*(spent g m S:ℝ) < (spent g m (basic g):ℝ) := by
  have h : (2-ε)*(extraCost m d b n:ℝ) < before m d b n :=
    ratio_real m w.weight w.small w.degree w.length (w.size.trans_le w.large_b) le_rfl
  have hu : (0:ℝ) < multiplier g := by exact_mod_cast unit_pos g
  have hl : (multiplier g:ℝ) * before m d b n ≤ spent g m (basic g) := by
    exact_mod_cast basic_low g m w.weight
  have hh : (spent g m S:ℝ) ≤ (multiplier g:ℝ) * extraCost m d b n := by
    exact_mod_cast hs.trans (backup_bound w)
  by_cases hε : 0 ≤ 2-ε
  · linarith only [mul_lt_mul_of_pos_left h hu,hl,mul_le_mul_of_nonneg_left hh hε]
  have h₀ : (0:ℝ) < (before m d b n:ℝ) := by
    have hm : 0 < m := by have := w.weight;omega
    have hd : 0 < d := by have := w.large;omega
    have hb := w.size.trans_le w.large_b
    unfold before
    positivity
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hε) (by positivity)).trans_lt
    ((mul_pos hu h₀).trans_le hl)

theorem escape (w : Family ε m s g) {S : Finset (Arc g)} (hf : usable g S)
    (hc : spent g m S < spent g m (basic g)) : s < (added g S).card := by
  by_contra! hh
  exact hc.not_ge (split_stable w hf (card_image_le.trans hh))

theorem abstract_escape (w : Family ε m s g)
    {P : Finset (Arc g)} (hp : P ⊆ basic g) {L : Finset (Vtx g × Vtx g)}
    (hok : abstractOK (graph g) P L (pair g))
    (h : listCost (graph g) (weight g m) P L < spent g m (basic g) ∨
      ∃ S, realizes (graph g) P L S ∧ amount (weight g m) S < spent g m (basic g)) :
    s < reachLimit m n * L.card := by
  let hb := metric_cap g m w.weight (by have := w.large;omega)
  obtain ⟨S,hs,hc⟩ : ∃ S, realizes (graph g) P L S ∧
      amount (weight g m) S < spent g m (basic g) := by
    rcases h with hh|hh
    · exact ⟨_,hb.access P L,(hb.actual P L).trans_lt hh⟩
    exact hh
  obtain ⟨U,hu,hU,hprice⟩ := hb.switch _ _ S hs
  have hh := escape w (restore _ _ _ hok hu) (hU.trans_lt hc)
  have hpaid := added_bound g m P U hp hu.1
  have ha : (added g U).card * (multiplier g*(m+1)) ≤ L.card*(multiplier g*reachLimit m n) :=
    Nat.le_of_add_le_add_left (hpaid.trans hprice)
  apply hh.trans_le
  apply Nat.le_of_mul_le_mul_right _ (unit_pos g)
  have hn : multiplier g ≤ multiplier g*(m+1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ((Nat.mul_le_mul_left _ hn).trans ha).trans_eq (by ring)

end
end Exchange.Resolved
