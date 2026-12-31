import RP.SF165.Ledger.Sole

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


omit [DecidableEq D] tune in
theorem exact_charge (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :
    total (book g T) (fun o => if J ∈ owners g P F (letter g o) then 1 else 0) =
      Era.load g P F T J := by
  rw [total.over,sumOver,Era.load]
  refine sum_congr rfl fun r _ => ?_
  change (∑ U ∈ g.active r.old,(if J ∈ owners g P F (word g U) then (1:ℚ) else 0)*r.len) = _
  simp only [ite_mul,one_mul,zero_mul,←sum_filter,sum_const,nsmul_eq_mul]
  rfl

omit [DecidableEq D] in
theorem pure_time (a : Season.Scene g P F h Y T) (J : Finset V) :
    ∑ i ∈ a.pureWords J,g.publicTime P h i ≤ Era.load g P F T J := by
  have hc := exact_charge g P F T J
  rw [total.row a.clock (fun i => if J ∈ owners g P F i then 1 else 0)] at hc
  rw [←hc,pureWords,sum_filter]
  refine sum_le_sum fun i _ => ?_
  split
  next hx =>
    have hv : J ∈ owners g P F i := hx.2.symm ▸ mem_singleton_self _
    rw [ite_eq_left hv,one_mul]
  exact mul_nonneg (by split <;> norm_num) (g.public_nn ..)

omit [DecidableEq D] tune in
theorem traffic_nn (g : Net V E D) (P F : Finset E)
    (T : Finset (Era V E)) (J : Finset V) : 0 ≤ Era.load g P F T J :=
  sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) r.pos.le

omit tune [DecidableEq D] in
theorem tag_mass (hc : ActualClock g P F h Y T)
    (A : Finset (Mask D)) (hA : A ⊆ g.labels P h) (f : Occ V E → ℚ) :
    (∑ i ∈ A,total (timesOf g T i) f) =
    total (book g T) (fun o => if letter g o ∈ A then f o else 0) := by
  rw [total.split hc]
  conv_lhs => rw [←inter_eq_right.mpr hA,←filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : i ∈ A
  · rw [ite_eq_left he]
    apply total.eq
    intro o ho
    simp only [(mem_times.mp ho).2,ite_eq_left he]
  rw [ite_eq_right he]
  symm
  apply sum_eq_zero
  intro o ho
  simp [(mem_times.mp ho).2,he]

def exceptions (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (L : Supply.ListOf D) (J : Finset V) (i : Mask D) :=
  i ∉ L.enabled ∨ g.publicTime P h i < Sale.tiny * age g P F T J

def penalty (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (L : Supply.ListOf D) (J : Finset V) (i : Mask D) :=
  (if exceptions g P F h T L J i then 40 else 0) * g.publicTime P h i +
    5*Cfg.σ*g.publicTime P h i

omit tune [DecidableEq D] in
theorem payrate (L : Supply.ListOf D) (J : Finset V) (i : Mask D) :
    5*Cfg.σ*g.publicTime P h i ≤ penalty g P F h T L J i :=
  le_add_of_nonneg_left (mul_nonneg (by split <;> norm_num) (g.public_nn ..))
omit [DecidableEq D] in
theorem penalty_all (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) (J : Finset V)
    (hm : Season.threshold Season.rounds ≤ Supply.Grades.mStar) :
    ∑ i ∈ a.pureWords J,penalty g P F h T L J i ≤ tolerance a L J := by
  let u := Sale.tiny*age g P F T J
  have hz : 0≤u := mul_nonneg Sale.tiny_pos.le (age_nn ..)
  have hc : ((a.pureWords J).card:ℚ)*u ≤ Cfg.ε*Era.load g P F T J := by
    have ht : ((a.pureWords J).card:ℚ) ≤ 2*(Supply.Grades.mStar:ℚ) := by
      exact_mod_cast (Sizes.basic_bound a J).trans (Nat.mul_le_mul_left _ ((a.high J).trans hm))
    have hv := two_age g P F T J
    have hw : (Supply.Grades.mStar:ℚ)*Sale.tiny ≤ Cfg.ε := by
      apply le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℚ)≤1))
        Sale.tiny_pos.le)
      rw [Sale.tiny,mul_div_cancel₀ _ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right ht hz)
    unfold u
    linarith only [mul_le_mul_of_nonneg_right hw (age_nn g P F T J),
      mul_le_mul_of_nonneg_left hv Cfg.ε_pos.le]
  have hp := sum_le_sum (s:=a.pureWords J) (g:=fun i =>
      40*(if i∉ L.enabled then g.publicTime P h i else 0)+40*u+5*Cfg.σ*g.publicTime P h i)
    (f:=fun i => penalty g P F h T L J i) (by
      intro i _
      have hv := g.public_nn P h i
      unfold penalty exceptions
      unfold u at *
      by_cases hi : i∉L.enabled
      · rw [ite_eq_left (Or.inl hi),ite_eq_left hi]
        linarith only [hz]
      simp only [hi,false_or,ite_false]
      split <;> linarith)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,←mul_sum] at hp
  have hd : 0 ≤ dormant a L J := sum_nonneg fun _ _ => by split;exact g.public_nn ..;exact le_rfl
  have h₄ := mul_le_mul_of_nonneg_left (pure_time a J) (show 0≤5*Cfg.σ by decide +kernel)
  unfold tolerance dormant at *
  linarith only [hp,hc,h₄,hd,mul_nonneg
    (show 0≤(1000000*Cfg.ε+100*Cfg.σ) - (40*Cfg.ε+5*Cfg.σ) by decide +kernel)
    (traffic_nn g P F T J)]

end
end R65.Ledger
