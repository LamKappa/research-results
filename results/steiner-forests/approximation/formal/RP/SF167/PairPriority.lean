import RP.SF167.ClosingSide
/-! The earlier receipt belongs to a word at a pure position. Its
complementary word only needs to occur at the very same time. -/
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

variable {b : Occ V E} {e : E}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hs : g.Routing P F s)


include hc hh hf in
theorem pair_avoids (hp : PairedSeat g P F T J i)
    (ht : LastSeat g P F T J) (hu : Pricing.priority g P h (finalMask g P F T J)=true)
    (hb : b ∈ allPairs g P F T j) (hj : Pricing.priority g P h j=true)
    (hd : i d ≠ 0) (hd' : j d ≠ 0) : False := by
  have hv : j ∈ g.labels P h :=
    (pair_to_mixed hb).2 ▸ listed hc (mem_filter.mp (pair_to_mixed hb).1).1
  let H := finalMask g P F T J
  have hn (e : D) (he : H e ≠ 0) (he' : j e ≠ 0) : False := by
    have hh' := last_posted hc ht
    have hne : H = j := Net.exclusive hh hh' hv ((Pricing.preferred hh hh').mp hu)
      ((Pricing.preferred hh hv).mp hj) he he'
    have h₁ := pair_size hc hf hb
    rw [←hne,last_private ht,card_singleton] at h₁
    contradiction
  obtain ⟨r,hr,U,hs,W,hW,ho,_,rfl,heq⟩ := hp
  obtain ⟨q,hq,hrq,h₂⟩ := follows hc hh hf hb hj hr hs ho hd hd'
  have hdW : word g W d ≠ 0 := by
    intro ha
    refine hn d ?_ hd'
    rw [show H=word g U+word g W from heq.symm,Pi.add_apply,ha,add_zero]
    exact hd
  obtain ⟨e,he⟩ := last_named ht
  have hw : waits g q e := by
    rw [wait_test hc hq,(last_iff.mp he).2]
    exact owner_age hc hq (occupied_iff.mpr
      ⟨d,private_name ho hd,(both h₂ hd').1⟩)
  apply hn _ he
  by_cases ha : word g U e ≠ 0
  · exact after_pure hrq h₂ hd' hs hd ha hw
  have hW' : word g W e ≠ 0 := by
    intro hw'
    apply he
    rw [←heq,Pi.add_apply,hw',add_zero]
    exact not_ne_iff.mp ha
  exact after_pure hrq h₂ hd' hW hdW hW' hw

end
end R67.Era
