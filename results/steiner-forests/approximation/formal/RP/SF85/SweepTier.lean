import RP.SF85.TierOutcome
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] 
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Sweep
open Tickets (Page)
variable [Nonempty V] [QCode D] {j₀ : ℕ}

theorem tier_at [tune : Precision] (hbase : baseRank=horizonAt (indexAt j₀)) (hj : j₀ < visits)
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h) (hf : g.Minimal P F)
    (hp : (g.labels P h).Nonempty) {p : E → Mask D} (hr : g.Routing P F p)
    (hy : Y ≤ g.bill F) (hm : supports cfg) (hpay : Covered g P F h Y T cfg)
    (hs : Rates.pricesOK (g.counter P h hp) s₀)
    (hrj : Rejection g P h cfg d s₀ (g.counter P h hp).tol) :
    average (sheets g P h (indexAt j₀)) (fun z =>
      contribution g P F h T p s₀ (realList g P h j₀ d z)) ≤
      startPrice g P F h Y+10*(2*ε*g.bill F+slice g P h j₀) := by
  let n := indexAt j₀
  let K := arity n
  obtain ⟨ha,h1,hwidth,hmax,hu⟩ := prepare_tier hj hbase
  obtain ⟨a,he⟩ := make (tune:=tune) hc hh hf hr hy
  have hb (z) (hz : z ∈ sheets g P h n) :
      contribution g P F h T p s₀ (realList g P h j₀ d z) ≤
        startPrice g P F h Y+10*a.lost (realList g P h j₀ d z) := by
    let menu := realList g P h j₀ d z
    obtain ⟨hl,hv,_,hk⟩ := actual_list hh hj d hz
    have hsiz (i) (hi : i ∈ menu.enabled) : (menu.packet i).items.card ≤ K :=
      (hk i hi).trans (Nat.le_succ _)
    have hl' (i) (hi : i ∈ menu.enabled) : (menu.packet i).items.card+1 ≤ baseRank := by
      exact (Nat.add_le_add_right (hk i hi) 1).trans h1
    let b : Board a cfg s₀ (g.counter P h hp).tol :=
      ⟨menu,hl,delay_bound a hj d hz,
       hv.mono (Nat.cast_le.mpr ((maximum_bound limitAt hj).trans (Nat.le_succ _))),
       hu.trans ((seat_cap hj).trans hm.1),hl',hm.2,hs,(charge_ok hp s₀ hs).1,
       toll_value hh hp,hrj _ hj z hz⟩
    have hp₁ := hpay a s₀ _ b K ha hsiz hwidth hmax hy
    have ht := price_after b hp₁ ha hwidth
    have hva : b.target=contribution g P F h T p s₀ menu := by
      unfold Board.target Board.credit contribution
      rw [he]
      rfl
    rw [hva] at ht
    change k*Y+_ ≤ _+10*a.lost menu at ht
    change contribution g P F h T p s₀ menu ≤ _+10*a.lost menu
    unfold startPrice
    linarith only [ht]
  have ht := average_mono hb
  rw [average_plus,average_flat (sheets_nonempty hh j₀),← average_mul] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.sweep_loss hj d hu) (by norm_num)))

omit [QCode D] [Nonempty V] in
theorem useful {n : ℕ} (hn : 10 ≤ n) {R : Prop} (f : ∀ [p : Precision],@baseRank p = n → R) : R :=
  @f ⟨n,hn⟩ rfl

omit [QCode D] [Nonempty V] in
theorem sufficient (n : ℕ) : 10 ≤ horizonAt n := by
  have hm : 1 ≤ arity n*visits^3 := Nat.mul_pos (arity_pos _) (pow_pos Sweep.positive _)
  unfold horizonAt;rw [Nat.mul_assoc]
  exact le_trans (by decide : 10 ≤ 10^6*1) (Nat.mul_le_mul_left _ hm)

end Scene
end Season
end Era
end
end R85
