import RP.SF165.Ledger.OneBank
import RP.SF165.Ledger.Seating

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


variable {S : Finset V} {m : V → ℚ}
omit [Fintype E] [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem patch_sum (a : Season.Scene g P F h Y T) (c : Public.Scene g P F h S m ρ Y T Z) :
    total (Era.book g T) (patch g P F f g₀) =
      (∑ J,∑ i ∈ exclusive g P F h J,total (timesOf g T i) (g₀ J)) +
      (∑ i ∈ g.labels P h,if mixed g P F i then total (timesOf g T i) f else 0) := by
  rw [total.split c.clock,←Brief.partition a]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro J _
    apply sum_congr rfl
    intro i hi
    apply total.eq
    intro o ho
    have h' := (mem_filter.mp hi).2
    exact split_pure c (mem_times.mp ho).1 (by rw [(mem_times.mp ho).2]; exact h')
  apply sum_congr rfl
  intro i _
  split
  next h =>
    exact total.eq (fun o ho => split_mixed (o:=o) (by rw [(mem_times.mp ho).2];exact h))
  exact rfl

def margin := 1000000*Cfg.ε+101*Cfg.σ+(100000*Cfg.ε+40*Cfg.σ)
omit tune in
theorem currency : margin + 910*Cfg.ε + (Cfg.δ+10*Cfg.ε) ≤ 8/(10:ℚ)^7 := by decide +kernel

omit [Fintype E] [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem missing_pos (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) :
    0 ≤ Coverage.lost a L := by
  apply sum_nonneg
  intro i _
  split
  · exact g.public_nn ..
  exact le_rfl

namespace Round
variable {B : Rails.Schedule a p Supply.Grades.seats}
    (mix : Multi a key L s₀ z B.other p f)
include M H₀ mix in
theorem collected :
    total (Era.book g T) (patch g P F f g₀) ≤
    (∑ i ∈ g.labels P h,initial a key L s₀ z B.other i) +
      (∑ J,publicCost a (N.names J) L s₀ τ z J) +
      (∑ J,adj a z J*(2*age g P F T J)) +
      margin*g.bill F + 110*Coverage.lost a L := by
  rw [patch_sum (a:=a) M.place]
  unfold margin
  linarith only [M.sole_total H₀ B,mix.total_cost,pooled a B.other key s₀ L z,premium_total a L]

variable [Nonempty V]
include M in
theorem joined (N : Registers a) (B : Rails.Schedule a p Supply.Grades.seats) :
    (∑ i ∈ g.labels P h,initial a key L s₀ z B.other i) +
    (∑ J,publicCost a (N.names J) L s₀ τ z J) +
    (∑ i ∈ g.labels P h,Role.trueDebit a L s₀ (returns a key) i (z i)) ≤
      (2+Cfg.w)*(g.bill F-g.volume h P) + 910*Cfg.ε*g.bill F := by
  have hv := Supply.Period.combined M N B (activeTime a z)
    (fun J => (M.bounds J).active_min) (fun J => (M.bounds J).total)
  unfold publicCost
  linarith only [hv,origin_total a L s₀ z B.other key,net_cap a]

include M H₀ mix in
theorem bound (hp : Rails.Last g P F T p) :
    (∑ i ∈ g.labels P h,Role.trueDebit a L s₀ (returns a key) i (z i)) ≤ release a b L := by
  have ht := M.all_charges mix H₀ hp
  have hx := M.collected H₀ mix
  have hh := M.joined N B
  have hm := mul_le_mul_of_nonneg_right currency (g.bill_nn F)
  have hs := mul_le_mul_of_nonneg_right (grade_sub M.book.grade) (g.bill_nn F)
  have hl := mul_le_mul_of_nonneg_right
    (show 110 ≤ missCost by decide +kernel) (missing_pos a L)
  unfold release feeCap
  linarith only [ht,hx,hh,hm,hs,hl]

variable [Nonempty D]
include M in
theorem billing
    (mix : ∀ p, Rails.Last g P F T p → ∀ B : Rails.Schedule a p Supply.Grades.seats,
      ∃ f,Multi a key L s₀ z B.other p f)
    (home : ∀ N : Registers a,∀ J,∃ f,Sole a (N.names J) L s₀ τ z J f) :
    (∑ i ∈ g.labels P h,Role.trueDebit a L s₀ (returns a key) i (z i)) ≤ release a b L := by
  obtain ⟨p,hp⟩ := Rails.choose a.clock
  obtain ⟨N⟩ := registers a
  obtain ⟨B⟩ := schedule M.book hp
  obtain ⟨f,hf⟩ := mix p hp B
  choose g₀ hg using home N
  exact M.bound (N:=N) hg hf hp

end Round
end
end R65.Ledger
