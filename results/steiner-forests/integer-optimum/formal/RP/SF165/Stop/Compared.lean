import RP.SF165.Stop.Discount
import RP.SF165.Stop.FinishService
import RP.SF165.Stop.Driver

/-! Every price on every reachable clock state is admissible for the
actual family of inquiries, without giving that family the comparison. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
    [QCode V] [QCode E] {d : Domain V E D} {F K : Finset (TrialID V E)}
    {a : Finset V → Crown V} {t : ℚ} {o : Exposure} {w : TrialID V E → ℚ}
    {k : ℕ} {m : Mesh} {v₀ : V}

namespace Domain


omit [Fintype E] [DecidableEq E] [QCode V] [QCode E] [DecidableEq V] in
theorem Ok.live_eq (hd : d.Ok) : d.points = live univ d.p := by
  ext v
  rw [live,mem_filter,and_iff_right (mem_univ v)]
  exact ⟨hd.pos v,fun hv => Classical.byContradiction fun hn => hv.ne (hd.gone v hn).symm⟩

variable (hd : d.Ok) (hk : Band.Enough Band.shifts k)
    (h : Field d.net d.stock F K d.p d.rank a t o w m)

include h in
theorem prices (j : ℕ) (r : d.Trial) (v₀ : V) :
    d.affordable r.val j ((register d.net d.stock F K d.p a w m (flow hd hk) v₀).price (flow hd hk) t o j r) := by
  have he : (flow hd hk).fresh r = live univ d.p \ r.val.1.2 := by
    change d.points \ r.val.1.2 = _
    rw [hd.live_eq]
  unfold Table.price
  split
  · apply finish_plain hd r.property
    rw [hd.live_eq]
    exact h.spend_early (hd.live_eq ▸ r.property.active) he
  split
  · apply finish_plain hd r.property
    rw [hd.live_eq]
    exact h.spend_middle he
  next hj =>
    let z := d.shop j r.val
    have ha : z.allow = true := decide_eq_true (not_lt.mp hj)
    have hz : z.weight = Clock.z (Cfg.N-j-1) := by
      change Clock.z (Cfg.N-(j+1)) = _
      rw [Nat.sub_sub]
    have hb := h.spend_late (z:=z) (A₀:=flow hd hk) (y₀:=r) (v₀:=v₀)
      (hd.shop_ok r.property j) hd.live_eq ha he rfl
    apply finish_service hd r.property
      (fun v => (adjust_range (g:=d.net) (F:=F) (K:=K) (a:=a) (w:=w) (m:=m)
        (M:=r.val.1.2) hd.nn v).1)
      (fun v => (adjust_range hd.nn v).2)
    rw [hd.live_eq,← hz]
    exact hb

include h in
theorem compare (hs : Shelter d.net F K d.p a) (hv : v₀ ∈ d.points) :
    d.Compared hd k hk t o (register d.net d.stock F K d.p a w m (flow hd hk) v₀) := by
  refine ⟨hd.live_eq.symm,rfl,?_,fun j _ r => prices hd hk h j r v₀⟩
  have he : (flow hd hk).fresh (origin hd) = d.points := d.fresh_start
  rw [hd.live_eq] at he hv
  rw [Units.mass,hd.live_eq]
  exact h.certified hs hv (subset_of_eq he.symm)

end Domain

end
end R65.Stop
