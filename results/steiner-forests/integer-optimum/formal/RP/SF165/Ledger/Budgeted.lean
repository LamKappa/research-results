import RP.SF165.Ledger.Binding

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ w : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}

variable [Fintype E] [QCode V] [QCode E] [QCode D] [Nonempty V] [Nonempty D]
  {key : Mask D → D} {Z : Finset (TrialID V E)} {z : Mask D → Rate.Action}
  {A : Rate.Atlas} {hp : (g.labels P h).Nonempty}

open Supply.Grades (indexAt seatsAt)
omit tune [Fintype E] [QCode V] [QCode E] [QCode D] [Nonempty V] [Nonempty D] in
theorem Allows.increase {t u : ℚ} (hc : Allows A g P h L s₀ w t) (ht : t ≤ u) :
    Allows A g P h L s₀ w u := by
  obtain ⟨W,hW,hu⟩ := hc
  exact ⟨W,hW,fun j hj => (hu j hj).trans ht⟩

omit [Fintype E] [QCode V] [QCode E] [Nonempty V] [Nonempty D] [QCode D] [DecidableEq D] in
theorem fit_seats {n : ℕ} (he : Graded n) : Season.threshold Season.rounds ≤ seatsAt n := by
  unfold Season.threshold Season.rounds
  rw [show Season.baseRank = _ from he]
  exact Nat.le_mul_of_pos_left _ (by decide : 0<25)

omit [QCode E] [QCode V] [Nonempty V] [Nonempty D] in
theorem actual_fee (a : Season.Scene g P F h Y T)
    (x : (Supply.spread a.history d).Idx) (ht : Graded (indexAt x.1.val)) :
    release a b (Supply.contents a.history d x) + 10*(Cfg.ε*g.bill F) ≤
      fees a.history F (Public.Meter.read g P F T (Public.lastName g P h) b) x := by
  have hc := Coverage.loss_by_draw a x.1.isLt d
    ((Supply.sheets g P h (indexAt x.1.val)).get_mem x.2) (fit_seats ht)
  unfold fees missFee release Supply.contents
  rw [add_right_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc cost_pos.le)

omit tune in
theorem covered (ha : Earns) (A : Rate.Atlas) (hp : (g.labels P h).Nonempty)
    (ho : g.free ⊆ P) (hn : ¬g.serves P)
    (hh : g.Progress P g.cost h) (hf : g.Minimal P F) (hr : g.Routing P F s)
    (c : Public.Scene g P F h (Public.seats g P h) (Public.award g P h) (Public.lastName g P h) Y T Z)
    (u : Public.Allocation g P F (Public.seats g P h) (Public.award g P h) (Public.lastName g P h) T b)
    (hk : Latest g P h key) (hs : Supply.Stated g P h s₀)
    (hv : Supply.Rejected g P h d s₀ (desk g P h hp).tol) (x : (Supply.spread hh d).Idx) :
    Allows A g P h (Supply.contents hh d x) s₀ (cash g P F T key (Rebate.extra g P F h T s))
      (fees hh F (Public.Meter.read g P F T (Public.lastName g P h) b) x) := by
  have hy := (g.group_volume c.timeline).trans
    ((g.vol_cover hh g.nn (g.covers_true hf.serves)).trans_eq (g.value_true F))
  apply Season.Scene.any_size (large (indexAt x.1.val))
  intro prec he
  obtain ⟨a,hs'⟩ := shared (prec:=prec) c.clock hh hf hr hy
  have B := draw a d hp hs hv x he
  have hc := settle (A:=A) ha ho hn c u hk hs B
  unfold returns at hc
  rw [hs'] at hc
  exact hc.increase (actual_fee _ x he)

omit tune in
theorem pays_all (ha : Earns) (A : Rate.Atlas) : App.Funds A := by
  intro V E D _ _ _ _ _ _ _ _ _ _ _ g P F h ho hn hh hf d hp Y T K b c u
  obtain ⟨s,hs⟩ := g.routes_of_completion hf.serves
  obtain ⟨key,hk,hb,hr⟩ := Rebate.usable c.clock hh hf hs hp
  refine ⟨_,hb,hr,?_⟩
  intro s₀ ht hv
  exact ⟨_,covered ha A hp ho hn hh hf hs c u hk ht hv,in_budget hh hf _ d⟩

end
end R65.Ledger
