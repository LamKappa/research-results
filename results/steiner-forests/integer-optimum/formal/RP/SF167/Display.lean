import RP.SF167.Transfers
import RP.SF167.Weights
import RP.SF167.Ordered

/-! Building the directed closure graph from an ordinary history and one
public list table. Missing rows can receive arcs but may not originate one. -/
namespace R67.Pricing
noncomputable section
open Finset Price
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P : Finset E} {h : History E}
    {i j : Mask D} {d : D}

structure Display (g : Net V E D) (P : Finset E) (h : History E) where
  eligible : Finset (Mask D)
  names : Mask D → Finset D
  first : Mask D → D
  valid : ∀ i ∈ eligible, i ∈ g.labels P h
  member : ∀ i ∈ eligible, first i ∈ names i
  supported : ∀ i ∈ eligible, ∀ d ∈ names i, i d ≠ 0

def fraction (g : Net V E D) (P : Finset E) (h : History E) (i : Mask D) :=
  min 1 (2*g.lastVisit P h i/g.publicTime P h i-1)

theorem preferred (hh : g.Progress P g.cost h) (hi : i ∈ g.labels P h) :
    priority g P h i = true ↔ 1 < g.x P h i := by
  rw [priority,decide_eq_true_eq,Net.x,lt_div_iff₀ (Net.endpoint_pos hh hi),one_mul]

theorem exposure_fraction (hh : g.Progress P g.cost h) (hi : i ∈ g.labels P h) :
    0 ≤ fraction g P h i ∧ fraction g P h i ≤ 1 ∧
    (priority g P h i = false → fraction g P h i = 1) := by
  obtain ⟨d,hd,he⟩ := Era.last_paid hh hi
  have hu := Net.named_max hh hi hd
  have hp := Net.exposure_iff.mpr hi
  unfold fraction
  refine ⟨le_min zero_le_one (sub_nonneg.mpr ((le_div_iff₀ hp).mpr ?_)),min_le_left ..,?_⟩
  · rw [one_mul,he]; exact hu
  intro hn
  have hh' := le_of_not_gt (mt (preferred hh hi).mpr (Bool.eq_false_iff.mp hn))
  rw [Net.x,div_le_iff₀ (Net.endpoint_pos hh hi),one_mul] at hh'
  exact min_eq_left (by rw [le_sub_iff_add_le,le_div_iff₀ hp];linarith only [hh'])

theorem exposure_time (hi : i ∈ g.labels P h) (hp : priority g P h i = true) :
    fraction g P h i*g.publicTime P h i = 2*g.lastVisit P h i-g.publicTime P h i := by
  have hy := Net.exposure_iff.mpr hi
  rw [priority,decide_eq_true_eq] at hp
  unfold fraction
  rw [min_eq_right (by rw [sub_le_iff_le_add,div_le_iff₀ hy];linarith only [hp]),
    sub_mul,div_mul_cancel₀ _ hy.ne',one_mul]

theorem other_mentions (hh : g.Progress P g.cost h) (hi : i ∈ g.labels P h)
    (hp : priority g P h i = true) (hd : i d ≠ 0) :
    (∑ j ∈ g.labels P h with i ≠ j ∧ j d ≠ 0, g.publicTime P h j)
      ≤ fraction g P h i * g.publicTime P h i := by
  have h₀ : (g.labels P h).filter (fun j => i ≠ j ∧ j d ≠ 0) =
      (g.mentions P h d).erase i := by
    ext j
    simp only [Net.mentions,mem_filter,mem_erase]
    exact ⟨fun ⟨h₁,h₂,h₃⟩ => ⟨Ne.symm h₂,h₁,h₃⟩,
      fun ⟨h₁,h₂,h₃⟩ => ⟨h₂,Ne.symm h₁,h₃⟩⟩
  have hm : i ∈ g.mentions P h d := mem_filter.mpr ⟨hi,hd⟩
  have he := sum_erase_add _ (g.publicTime P h) hm
  rw [Net.all_visits hh] at he
  rw [h₀,exposure_time hi hp]
  linarith only [he, Net.after_user (g:=g) (P:=P) (h:=h) hd]

variable (hh : g.Progress P g.cost h) (q : Display g P h)
  {hp : (g.labels P h).Nonempty} {s : Mask D → ℚ}

def announced (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) :=
  ∀ i ∈ g.labels P h, 0 ≤ s i ∧ s i ≤ cap (priority g P h i)

theorem within_cap (hs : Auction.pricesOK (desk g P h hp) s) :
    announced g P h ((desk g P h hp).shown s) := by
  intro i hi
  unfold Auction.Desk.shown
  exact ⟨le_min (r_pos.le.trans ((desk _ _ _ hp).cap_range i).1) (hs i hi).1,min_le_left ..⟩

def display (hs : announced g P h s) : Board (Mask D) where
  rows := g.labels P h
  eligible := q.eligible
  sub := fun _ => q.valid _
  y := g.publicTime P h
  pos := fun _ => Net.exposure_iff.mpr
  s := s
  f := fraction g P h
  pref := priority g P h
  prices i hi := ⟨(hs i hi).1,(hs i hi).2,exposure_fraction hh hi⟩
  arc i j := ∃ d ∈ q.names i, j d ≠ 0
  self i hi := ⟨_,q.member i hi,q.supported _ hi _ (q.member _ hi)⟩
  notice i j := i ≠ j ∧ j (q.first i) ≠ 0
  advances i hi j hj hq := ⟨⟨_,q.member _ hi,hq.2⟩, by
    intro h₁
    apply Bool.eq_false_iff.mpr
    intro h₂
    exact hq.1 (Net.exclusive hh (q.valid _ hi) hj ((preferred hh (q.valid _ hi)).mp h₁)
      ((preferred hh hj).mp h₂) (q.supported _ hi _ (q.member _ hi)) hq.2)⟩
  time i hi hp := by
    have hq := other_mentions hh (q.valid i hi) hp (q.supported i hi _ (q.member i hi))
    refine le_trans ?_ hq
    apply le_of_eq
    apply sum_congr
    · ext j; simp only [mem_filter]
    · exact fun _ _ => rfl

end
end R67.Pricing
