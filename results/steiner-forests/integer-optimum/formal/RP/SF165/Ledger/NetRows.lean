import RP.SF165.Ledger.Service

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

open R67.Era.Season.Scene.Brief (one_floor singleTime nonSingle more two_parts young
  exclusive waiting withinOwners switchable stranded mixed position_exclusive width_positive)
variable {key : Mask D → D} {z : Mask D → Rate.Action} {Q : Partition V}

def initial (a : Season.Scene g P F h Y T) (key : Mask D → D)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (Q : Partition V) (i : Mask D) :=
  background a key L s₀ z Q i + total (timesOf g T i) (credit a z)

omit tune [DecidableEq D] in
theorem weight_mono : Monotone weightFee :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (Nat.cast_le.mpr h) _) (by decide +kernel))

omit [DecidableEq D] in
theorem low_weight (a : Season.Scene g P F h Y T) (i : Mask D) :
    (-1)*singleTime g F T i + Cfg.w*nonSingle g F T i +
     Rate.C*more g F T i ≤ total (timesOf g T i) (fun o => weightFee (weight g F o)) := by
  rw [singleTime,nonSingle,more,←total.scale,←total.scale,←total.scale,←total.add,←total.add]
  apply total.le
  intro b hb
  have hv := width_positive a (mem_times.mp hb).1
  generalize weight g F b=n at *
  rcases (by omega : n=1 ∨ n=2 ∨ 3≤n) with h|h|h
  · subst n
    decide +kernel
  · subst n
    decide +kernel
  refine le_trans ?_ (weight_mono h)
  rw [ite_eq_right (show ¬n=1 by omega),ite_eq_right (show ¬n=1 by omega),
    ite_eq_left (show 2<n from h)]
  decide +kernel

omit [DecidableEq D] in
theorem net_cap (a : Season.Scene g P F h Y T) :
    total (book g T) (fun o => weightFee (weight g F o))+g.bill F ≤
      (2+Cfg.w)*(g.bill F-g.volume h P) := by
  have h₀ : total (book g T) (fun o => weightFee (weight g F o)) =
      total (book g T) (fun o => Rate.C*(weight g F o:ℚ)-(2+Cfg.w)*(1:ℚ)) :=
    total.eq (fun o _ => by unfold weightFee Rate.C;ring)
  rw [h₀,total.sub,total.scale,total.scale,Brief.unit_volume a]
  have hv := mul_le_mul_of_nonneg_left (whole_price F a.clock a.history)
    (by decide +kernel : 0 ≤ Rate.C)
  unfold Rate.C at hv ⊢
  linarith only [hv]

omit [DecidableEq D] in
theorem credit_total (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) :
    ∑ i ∈ g.labels P h,total (timesOf g T i) (credit a z) =
      ∑ i ∈ g.labels P h, Cfg.r*(z i).v*(∑ o ∈ book g T,Rebate.extra g P F h T a.paths o i) := by
  rw [←total.split a.clock]
  simp only [total,credit,mul_sum,sum_mul]
  rw [sum_comm (s:=book g T)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun o _ => ?_
  unfold Rebate.extra
  split <;> ring

omit [DecidableEq D] in
theorem origin_total (a : Season.Scene g P F h Y T) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (Q : Partition V) (key : Mask D → D) :
    (∑ i ∈ g.labels P h,initial a key L s₀ z Q i) +
    (∑ i ∈ g.labels P h,Role.trueDebit a L s₀ (returns a key) i (z i)) =
      total (book g T) (fun o => weightFee (weight g F o))+
      ∑ i ∈ g.labels P h,anchor a Q s₀ (activeTime a z) i*g.publicTime P h i := by
  unfold initial
  rw [sum_add_distrib,credit_total,total.split a.clock,←sum_add_distrib,←sum_add_distrib,
    ←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold background Role.trueDebit rateDebt returns cash
  ring

omit [DecidableEq D] in
theorem flat_benefit (a : Season.Scene g P F h Y T) (key : Mask D → D) (hi : 0 ≤ (z i).v) :
    (-1+Cfg.r*(z i).v)*singleTime g F T i + Cfg.w*nonSingle g F T i +
      Rate.C*more g F T i ≤ total (timesOf g T i) (fun o => weightFee (weight g F o))+
        Cfg.r*(z i).v*flatRate g P F T key i := by
  have hl := mul_le_mul_of_nonneg_left (one_floor key g P F T i) (mul_nonneg Cfg.r_pos.le hi)
  linarith only [hl,low_weight a i]

end
end R65.Ledger
