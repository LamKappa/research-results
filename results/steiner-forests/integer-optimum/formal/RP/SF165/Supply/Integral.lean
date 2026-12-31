import RP.SF165.Supply.Notice

/-! Exact finite common-threshold integration, including the endpoints
of the price grid and all actual hazard and participation values. -/
namespace R65.Supply.Period
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene (Partition together)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)
open R65.Supply.Pins (Ordinary Credit Denied span fullDues capital purse gross)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j : Mask D} {I B S : Finset (Mask D)}
    {s : Mask D → ℚ} {τ v : ℚ} {b : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {N : Finset V → Finset D} {Q : Partition V}
    {z : Mask D → Rate.Action} {O : Finset (Finset V)}

structure Clock (g : Net V E D) (P : Finset E) (h : History E) (z : Mask D → Rate.Action) where
  times : Finset ℚ
  mass : ℚ → ℚ
  nonneg : ∀ v ∈ times,0≤mass v
  top : Cfg.Q ∈ times
  bound : ∀ v ∈ times,v≤Cfg.Q
  allow : ∀ i ∈ g.labels P h,(z i).allow ∈ times
  hazard : ∀ i ∈ g.labels P h,(z i).hazard ∈ times
  left : ∀ u ∈ times,(∑ v ∈ times,if v≤u then mass v else 0)=u

omit [QCode V] [QCode E] [QCode D] prec₀ in
theorem ticks (hz : Ledger.Pays g P h b s z) : Nonempty (Clock g P h z) := by
  let U := insert Cfg.Q (((g.labels P h).image fun i => (z i).allow) ∪
    ((g.labels P h).image fun i => (z i).hazard))
  have h (v) (hv : v ∈ U) : 0 ≤ v ∧ v ≤ Cfg.Q := by
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨by norm_num [Cfg.Q],le_rfl⟩
    rcases mem_union.mp hv with hv|hv <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp hv <;>
      obtain ⟨h₀,h₁,h₂,_⟩ := (hz.money _ hi).authorize
    · exact ⟨h₀,h₁.trans h₂⟩
    exact ⟨h₀.trans h₁,h₂⟩
  obtain ⟨d,hd,hs⟩ := levels_exist U (fun v h₀ => (h v h₀).1)
  exact ⟨⟨U,d,hd,mem_insert_self ..,fun v h₀ => (h v h₀).2,
    fun _ hi => mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hi)),
    fun _ hi => mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hi)),hs⟩⟩

namespace Clock
variable (a : Clock g P h z)
section
omit [QCode V] [QCode E] [QCode D] [DecidableEq D] prec₀

theorem sum : (∑ v ∈ a.times,a.mass v)=Cfg.Q := by
  simpa only [sum_ite_of_true a.bound] using a.left _ a.top

theorem positive (hv : v ∈ a.times) (hp : 0 < a.mass v) : 0 < v := by
  have hs : a.mass v ≤ ∑ t ∈ a.times, if t≤v then a.mass t else 0 := by
    simpa only [le_refl,ite_true] using
      (single_le_sum (f:=fun t => if t≤v then a.mass t else 0)
        (fun t ht => by split <;> first | exact a.nonneg _ ht | exact le_rfl) hv)
  exact hp.trans_le (hs.trans_eq (a.left _ hv))

theorem before (hv : v ∈ a.times) (x : ℚ) :
    (∑ t ∈ a.times,a.mass t*(if t ≤ v then x else 0))=v*x := by
  conv_rhs => rw [←a.left v hv]
  simp only [sum_mul,ite_mul,zero_mul,mul_ite,mul_zero]

theorem after (hv : v ∈ a.times) (x : ℚ) :
    (∑ t ∈ a.times,a.mass t*(if v < t then x else 0))=(Cfg.Q-v)*x := by
  have hg : (∑ t ∈ a.times,a.mass t*(if v < t then x else 0))+
      (∑ t ∈ a.times,a.mass t*(if t ≤ v then x else 0))=Cfg.Q*x := by
    rw [← sum_add_distrib,←a.sum,Finset.sum_mul]
    apply sum_congr rfl
    intro t _
    rcases le_or_gt t v with h|h
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),mul_zero,zero_add]
    rw [ite_eq_left h,ite_eq_right (not_le.mpr h),mul_zero,add_zero]
  rw [a.before hv] at hg
  linarith only [hg]
end

section
omit [QCode V] [QCode E] [QCode D] [DecidableEq D]

theorem aggregate (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) :
    (∑ v ∈ a.times,a.mass v * valueAt c J R s z v) = first c J R s z := by
  simp only [first,valueAt,mul_add,sum_add_distrib,mul_sum]
  rw [sum_comm (s:=a.times),sum_comm (s:=a.times)]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := (mem_filter.mp hi).1
    unfold earlyAt firstEarly
    simp only [mul_add,sum_add_distrib,a.before (a.allow i h),a.after (a.hazard i h)]
  exact sum_congr rfl fun i hi => a.after (a.hazard i hi) _

end

variable [Fintype E] [Nonempty V]
include a in
theorem priced (u : Ordinary c s b N) (hz : Ledger.Pays g P h b s z)
    (hτ : 0≤τ) (hd : Denied g P h s τ b .full)
    (hO : O.card ≤ Grades.groups Grades.seats)
    (hB : B ⊆ g.labels P h) (hm : Port.Resolves (O.biUnion N) B) :
    Cfg.Q*gross g P h s B + (∑ J ∈ O,first c J (N J) s z) ≤
      Cfg.Q*((∑ J ∈ O,capital c J τ)+(B.card:ℚ)*τ/Cfg.phys) := by
  have he (v) (hv : v ∈ a.times) :
      a.mass v*(gross g P h s B + ∑ J ∈ O,valueAt c J (N J) s z v) ≤
      a.mass v*((∑ J ∈ O,capital c J τ)+(B.card:ℚ)*τ/Cfg.phys) := by
    rcases (a.nonneg _ hv).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (perThreshold u hz hτ hd hO hB hm (a.positive hv h)) h.le
  have hh := sum_le_sum he
  simp only [mul_add,sum_add_distrib,←sum_mul,a.sum] at hh
  have hx : (∑ v ∈ a.times,a.mass v * ∑ J ∈ O,valueAt c J (N J) s z v) =
      ∑ J ∈ O,first c J (N J) s z := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => a.aggregate ..
  rw [hx] at hh
  rw [mul_add Cfg.Q (∑ J ∈ O,capital c J τ)]
  exact hh
end Clock
end
end R65.Supply.Period
