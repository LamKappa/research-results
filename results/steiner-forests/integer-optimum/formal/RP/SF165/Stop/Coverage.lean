import RP.SF165.Stop.Auction
import RP.SF165.Stop.Rent

/-! A whole material comparison can be quoted one component at a time.
All older claimants in it are charged at their full original prize.
The price points from a failed search may have either sign here. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

variable {m : Shop V} {z : V → ℚ}

def licensed (m : Shop V) (g : Net V E D) (F : Finset E) (S : Finset V) (q : V → ℚ) :=
  ∀ v ∈ S, q v < m.prize v →
    m.allow = true ∧ v ∈ m.fresh ∧
      ∃ u ∈ m.origin, m.priority v ≤ m.priority u ∧ m.prize u ≤ q v ∧ g.walk F v u

omit [Fintype V] [DecidableEq V] in
theorem licensed.more (h : licensed m g F S q) (hf : F ⊆ H) :
    licensed m g H S q := by
  intro v hv he
  obtain ⟨ha,hm,u,hu,hr,hp,hw⟩ := h _ hv he
  exact ⟨ha,hm,u,hu,hr,hp,g.lift_walk hw hf⟩

def mixed (g : Net V E D) (F : Finset E) (X : Finset V) (p q : V → ℚ) (σ : ℚ) :=
  (1-σ)*rent g F X p + σ*rent g F X q

omit [Fintype V] [DecidableEq V] in
theorem ordinary_license (m : Shop V) (g : Net V E D) (H : Finset E) (S : Finset V) :
    licensed m g H S m.prize := fun _ _ h => (lt_irrefl _ h).elim

theorem ordinary_mixed (g : Net V E D) (F : Finset E) (S : Finset V) (p : V → ℚ) (a : ℚ) :
    mixed g F S p p a = rent g F S p := by
  unfold mixed
  ring

omit [Fintype V] in
theorem mask_bound (p : V → ℚ) (hx : x ∈ X) (hu : x ∈ U) :
    p x ≤ peak (Band.masked p X) U :=
  (show p x = Band.masked p X x from (ite_eq_left hx).symm).trans_le (le_peak _ hu)

theorem price_row (hd : m.dual g N z) (hf : F ⊆ N)
    (hx : m.keys ⊆ X) (hc : ∀ v, q v ≤ m.prize v) (ha : licensed m g F X q)
    (hu : U ∈ g.parts F) :
    (∑ v ∈ m.keys ∩ U, z v) ≤
      g.bill (g.partEdges F F U) + (1-m.weight)*peak (Band.masked m.prize X) U +
        m.weight*peak (Band.masked q X) U := by
  let w : Lot V E := ((g.partEdges F F U,m.keys ∩ U),
    peak (Band.masked m.prize X) U,peak (Band.masked q X) U)
  have hw : m.Valid g N w := by
    refine ⟨(g.owned_sub ..).trans hf,inter_subset_left,
      fun _ hi _ hj => g.owned_joins hu _ (mem_inter.mp hi).2 _ (mem_inter.mp hj).2,
      peak_nn ..,?_,fun _ hi => mask_bound _ (hx (mem_inter.mp hi).1) (mem_inter.mp hi).2,?_⟩
    · apply peak_le (peak_nn _ _)
      intro v hv
      refine le_trans ?_ (le_peak _ hv)
      unfold Band.masked
      split
      · exact hc _
      exact le_rfl
    intro v hv hh
    have hvu := (mem_inter.mp hv).2
    have hvx := hx (mem_inter.mp hv).1
    have hvq : q v ≤ w.2.2 := mask_bound _ hvx hvu
    obtain ⟨ha',hf',u,hu',hr,hp,hvu'⟩ := ha _ hvx (hvq.trans_lt hh)
    have huU : u ∈ U := (tagged.mp (g.walk_const hvu' (g.const_part hu))).mp hvu
    exact ⟨ha',hf',u,hu',hr,hp.trans hvq,g.owned_joins hu _ hvu _ huU⟩
  exact (hd _ hw).trans_eq (by rw [Shop.ask,Shop.fee,← add_assoc])

theorem full_price (hd : m.dual g N z) (hf : F ⊆ N)
    (hx : m.keys ⊆ X) (hc : ∀ v, q v ≤ m.prize v) (ha : licensed m g F X q) :
    Units.mass z m.keys ≤ g.bill F + mixed g F X m.prize q m.weight := by
  have hh := sum_le_sum fun _ hu => price_row hd hf hx hc ha hu
  rw [g.sum_parts,sum_add_distrib,sum_add_distrib,g.owned_bill,← mul_sum,← mul_sum] at hh
  rw [mixed,← add_assoc]
  exact hh

end
end R65.Stop.NetCost
