import RP.SF165.Ledger.Payees
import RP.SF167.PairPriority

/-! Compatibility with previously reserved two-owner cuts. A pure position
may reach an endpoint of a last name through a chain of original demands. -/
namespace R65.Rebate
open R67 R67.Era Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D} {b : Occ V E} {e : E}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hs : g.Routing P F s)

def Touch (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (r : Era V E) (U : Finset V) :=
  ∀ f : V → Prop, (∀ u v,g.walk r.old u v → f u → f v) →
    (∀ d, f (g.ask d).1 ↔ f (g.ask d).2) → (∀ u ∈ U,f u) →
    ∃ e, finalMask g P F T J e ≠ 0 ∧ f (g.ask e).1

def tagPair (g : Net V E D) (q : Era V E) (j : Mask D) (x : V) :=
  g.block q.old x ∈ showing g q j

theorem upward {u v : V} (ho : r.old ⊆ q.old) (hw : g.walk r.old u v) (hz : tagPair g q j u) :
    tagPair g q j v := by
  unfold tagPair at *
  rw [← g.block_eq.mpr (g.lift_walk hw ho)]
  exact hz

theorem paired (ht : TwiceAt g q j) (d : D) :
    tagPair g q j (g.ask d).1 ↔ tagPair g q j (g.ask d).2 := by
  by_cases hs : waits g q d
  · have hk (x) (hx : x ∈ positions g q d) : x ∈ showing g q j ↔ j d ≠ 0 := by
      constructor
      · intro hi
        rw [← (mem_filter.mp hi).2]
        exact (at_site hs hx).2
      intro hj
      rw [(both ht hj).2]
      exact hx
    exact (hk _ (mem_insert_self _ _)).trans (hk _ (mem_insert_of_mem (mem_singleton_self _))).symm
  · have h₀ : g.walk q.old (g.ask d).1 (g.ask d).2 := not_not.mp hs
    unfold tagPair
    rw [g.block_eq.mpr h₀]

theorem row_inside (hrq : r.old ⊆ q.old) (ht : TwiceAt g q j)
    (hx : U ∈ g.active r.old) (hd : word g U d ≠ 0) (hj : j d ≠ 0) :
    ∀ u ∈ U, tagPair g q j u := by
  obtain ⟨W,hw,hs⟩ := lifts_to hrq ((on_row hx).mp hd).2
  have hp : W ∈ showing g q j := (both ht hj).2.symm ▸ hw
  intro u hu
  unfold tagPair
  rw [← (g.eq_of_in_part (parent_part (mem_filter.mp hp).1) u).mp (hs hu)]
  exact hp

include hc hh hf in
theorem safe (r₀ : Hold g P F h T J) (hv : Fav g P F h T J)
    (hr : r ∈ T) (hu : U ∈ g.active r.old) (ho : owners g P F (word g U) = {J})
    (hit : Touch g P F T J r U) : Safe g P F h T (word g U) := by
  rintro j ⟨b,hb⟩ hj d hd
  by_contra hn
  obtain ⟨q,hq,hl,h₂⟩ := follows hc hh hf hb hj hr hu ho hn hd
  obtain ⟨e,he,he'⟩ := hit _ (fun _ _ => upward hl) (paired h₂) (row_inside hl h₂ hu hn hd)
  have hw : waits g q e := (wait_test hc hq).mpr (by
    rw [(last_iff.mp he).2]
    exact owner_age hc hq (occupied_iff.mpr ⟨d,private_name ho hn,(both h₂ hd).1⟩))
  have hn' : j e ≠ 0 := by
    rw [← (mem_filter.mp he').2]
    exact (at_site hw (mem_insert_self _ _)).2
  have ha : j ∈ g.labels P h :=
    (pair_to_mixed hb).2 ▸ listed hc (mem_filter.mp (pair_to_mixed hb).1).1
  have h₁ := last_posted hc (last hc r₀)
  have eq := Net.exclusive hh h₁ ha ((Pricing.preferred hh h₁).mp hv)
    ((Pricing.preferred hh ha).mp hj) he hn'
  have hh' := pair_size hc hf hb
  rw [← eq,last_private (last hc r₀),card_singleton] at hh'
  contradiction

end
end R65.Rebate
