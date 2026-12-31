import RP.SF165.Ledger.Sole
import RP.SF165.Ledger.NetRows
import RP.SF165.Supply.Bridge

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

open R67.Era.Season.Scene.Brief (realUse one_floor singleTime nonSingle more two_parts young
  exclusive waiting withinOwners switchable stranded mixed position_exclusive width_positive)
open Supply.Pins (span span_time span_one fullDues wallet later live)
variable {key : Mask D → D} {z : Mask D → Rate.Action} {Q : Partition V}
    {N : Registers a} {f n : Occ V E → ℚ} {R : Finset D}

variable {g₀ : Finset V → Occ V E → ℚ}

variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z)
  (B₀ : Multi a key L s₀ z Q p f)
  (H₀ : ∀ J,Sole a (N.names J) L s₀ τ z J (g₀ J))

namespace Round
include M

theorem v_positive (hi : i ∈ g.labels P h) : 0 ≤ (z i).v :=
  (M.terms.money i hi).range.1.trans (M.terms.money i hi).range.2.1

theorem credit_positive (o : Occ V E) : 0 ≤ credit a z o := by
  apply sum_nonneg
  intro i hi
  split
  · exact mul_nonneg (mul_nonneg Cfg.r_pos.le (M.v_positive hi)) (Rebate.at_tilt ..).1.le
  exact le_rfl

theorem time_range (J : Finset V) :
    Cfg.active ≤ activeTime a z J ∧ activeTime a z J ≤ Cfg.o :=
  ⟨(M.bounds J).active_min,(M.bounds J).total⟩

theorem primary_peak (ho : owners g P F i={J}) :
    largest g P F (activeTime a z) i = activeTime a z J := by
  unfold largest
  have ht : 0 ≤ activeTime a z J := (by decide +kernel : 0≤Cfg.active).trans (M.time_range J).1
  apply le_antisymm
  · apply max'_le
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact ht
    obtain ⟨K,hK,rfl⟩ := mem_image.mp hv
    exact le_of_eq (congrArg (activeTime a z) (mem_singleton.mp (ho ▸ hK)))
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (ho.symm ▸ mem_singleton_self J)))

theorem anchor_eq (B : Rails.Schedule a p Supply.Grades.seats) (hi : i ∈ a.pureWords J) :
    anchor a B.other s₀ (activeTime a z) i = (1-activeTime a z J)*s₀ i := by
  obtain ⟨hi',hk,ho⟩ := mem_filter.mp hi
  have h₁ : i ∈ withinOwners a a.baseGroups := mem_filter.mpr ⟨hi',hk.1,same_pure B.base ho⟩
  have h₂ : i ∈ withinOwners a B.other := mem_filter.mpr ⟨hi',hk.1,same_pure B.pair ho⟩
  have hx : ¬switchable a i := fun h => h.1 hk.1
  rw [anchor,ite_eq_left h₁,ite_eq_left h₂,M.primary_peak ho,reroute,ite_eq_right hx]
  ring

theorem basic_code (hi : i ∈ a.pureWords J) :
    Role.truePrice a L i (z i) ≤ (z i).K+(if i ∉ L.enabled then 10 else 0) := by
  by_cases he : i ∈ L.enabled
  · rw [ite_eq_right (not_not.mpr he),Role.truePrice,ite_eq_left
      (show Role.funded a L i from ⟨(mem_filter.mp hi).2.1.1,.inl he⟩),add_zero]
  obtain ⟨_,_,_,_,_,_,hl,_,_,hd,_,hn⟩ := (M.terms.money _ (mem_filter.mp hi).1).range
  rw [ite_eq_left he,Role.truePrice]
  split_ifs <;> linarith only [hl,hd,hn]

theorem main_entry (B : Rails.Schedule a p Supply.Grades.seats) (hi : i ∈ a.pureWords J) :
    ticket a s₀ z i - activeTime a z J*(s₀ i*g.publicTime P h i) ≤
    initial a key L s₀ z B.other i + 10*(if i ∉ L.enabled then g.publicTime P h i else 0) := by
  have h₁ := flat_benefit a key (M.v_positive (mem_filter.mp hi).1)
  have h₂ := mul_le_mul_of_nonneg_right (M.basic_code hi) (g.public_nn P h i)
  have h₃ := two_parts a i
  rw [ticket,initial,background,M.anchor_eq B hi]
  unfold Rate.S Rate.H
  have hz := congrArg (fun v => (s₀ i-s₀ i*(z i).v-(z i).K)*v) h₃
  by_cases he : i ∉ L.enabled
  · rw [ite_eq_left he] at h₂ ⊢
    linarith only [h₁,h₂,hz]
  rw [ite_eq_right he] at h₂ ⊢
  linarith only [h₁,h₂,hz]

theorem youth (Q : Partition V) (R : Finset D) (hi : i ∈ young a J) :
    -(Cfg.σ*g.publicTime P h i) ≤ initial a key L s₀ z Q i +
      Supply.Period.earlyCash a R s₀ L z i := by
  have hx := Supply.Period.early_floor M Q R hi
  have hz := total.nn (A:=timesOf g T i) (fun o _ => M.credit_positive o)
  unfold initial
  linarith only [hx,hz]

end Round
end
end R65.Ledger
