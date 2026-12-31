import RP.SF165.Ledger.Origin
import RP.SF165.Ledger.Patches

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


omit [DecidableEq D] in
theorem private_split (a : Season.Scene g P F h Y T) (J : Finset V) (f : Mask D → ℚ) :
    ∑ i ∈ exclusive g P F h J,f i =
      (∑ i ∈ young a J,f i)+(∑ i ∈ a.pureWords J,f i) := by
  simp only [exclusive,young,pureWords,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ho : owners g P F i = {J} <;> by_cases hi : a.basic i <;>
    simp [Season.Scene.early,ho,hi]

omit [DecidableEq D] in
theorem support_empty (hn : ¬mixed g P F i) (J : Finset V) : support a z J i = 0 := by
  have hv : total (timesOf g T i) (waiting a J)=0 := by
    apply sum_eq_zero
    intro o ho
    rw [waiting,ite_eq_right,zero_mul]
    exact fun h => hn ((mem_times.mp ho).2 ▸ h.2.1)
  have h₁ : total (timesOf g T i) (specialPay a z J)=0 := by
    apply sum_eq_zero
    intro o ho
    rw [specialPay,ite_eq_right,zero_mul]
    exact fun h => hn ((mem_times.mp ho).2 ▸ h.1)
  simp only [support,passive,h₁,hv,hn,false_and,ite_false,zero_mul,mul_zero,add_zero]

omit [DecidableEq D] in
theorem yearly (a : Season.Scene g P F h Y T) (J : Finset V)
    (R : Finset D) (s₀ : Mask D → ℚ) (L : Supply.ListOf D) (z : Mask D → Rate.Action) (τ : ℚ) :
    Supply.Period.first a J R s₀ z+wallet a J R s₀ L τ (activeTime a z J) + advance a z J =
    (∑ i ∈ young a J,Supply.Period.earlyCash a R s₀ L z i)+
      (∑ i ∈ g.labels P h,support a z J i)+budget a R L s₀ τ z J := by
  rw [advance,budget,Supply.Period.wait_total]
  linarith only [Supply.Period.exact_bill a J R s₀ L z]

omit [DecidableEq D] in
theorem pooled (a : Season.Scene g P F h Y T) (Q : Partition V) (key : Mask D → D)
    (s₀ : Mask D → ℚ) (L : Supply.ListOf D) (z : Mask D → Rate.Action) :
    (∑ J,∑ i ∈ exclusive g P F h J,initial a key L s₀ z Q i) +
      (∑ i ∈ g.labels P h,if mixed g P F i then income a key L s₀ z Q i else 0) =
    (∑ i ∈ g.labels P h,initial a key L s₀ z Q i) +
      ∑ J,∑ i ∈ g.labels P h,support a z J i := by
  rw [←Brief.partition a (initial a key L s₀ z Q),sum_comm (s:=univ) (t:=g.labels P h),
    add_assoc,←sum_add_distrib]
  apply congrArg (_+·)
  apply sum_congr rfl
  intro i _
  by_cases hm : mixed g P F i
  · rw [ite_eq_left hm,ite_eq_left hm]
    rfl
  simp only [hm,ite_false,support_empty hm,sum_const_zero,add_zero]

omit [DecidableEq D] in
theorem exposure_cap [Fintype E] (a : Season.Scene g P F h Y T) :
    ∑ J,∑ i ∈ young a J,g.publicTime P h i ≤ g.bill F := by
  have hx := Brief.partition a (g.publicTime P h)
  have hs : 0 ≤ (∑ i ∈ g.labels P h,
      if mixed g P F i then g.publicTime P h i else 0) :=
    sum_nonneg fun i _ => by split;exact g.public_nn ..; exact le_rfl
  have ht := (g.vol_cover a.history g.nn (g.covers_true a.minimal.serves)).trans_eq (g.value_true F)
  apply le_trans (b:=∑ J,∑ i ∈ exclusive g P F h J,g.publicTime P h i)
  · apply sum_le_sum
    intro J _
    exact sum_le_sum_of_subset_of_nonneg (fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩) (fun _ _ _ => g.public_nn ..)
  rw [Net.labels_sum a.history] at hx
  linarith only [hx,ht,hs]

omit [DecidableEq D] in
theorem missing_sum (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) :
    (∑ J,dormant a L J) = Coverage.lost a L := by
  simp only [dormant,pureWords,sum_filter]
  rw [sum_comm,Coverage.lost]
  apply sum_congr rfl
  intro i _
  by_cases hb : a.basic i
  · obtain ⟨J,hJ⟩ := card_eq_one.mp hb.2
    rw [sum_eq_single_of_mem J (mem_univ _)]
    · simp [hb,hJ]
    intro K _ hn
    exact ite_eq_right fun he => hn (singleton_inj.mp (he.2.symm.trans hJ))
  simp [hb]

omit [DecidableEq D] in
theorem tolerances (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) :
    (∑ J,tolerance a L J) ≤ (1000000*Cfg.ε+100*Cfg.σ)*g.bill F + 100*Coverage.lost a L := by
  simp only [tolerance,sum_add_distrib,←mul_sum,missing_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (total_load a.clock a.minimal a.history)
    (by decide +kernel)) le_rfl

end
end R65.Ledger
