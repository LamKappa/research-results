import RP.SF165.Public.Layer
import RP.SF167.TimeEvolve
namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}
variable {T : Finset (Era V E)} {r q : Era V E} {Y : ℚ}
    {Z L K : Finset (TrialID V E)} {a : TrialID V E} {W J : Finset V}


variable {A D' : Era V E → Prop} (hc : R67.Clock g P Z h 0 Y T)
include hc

theorem upto (hr : r ∈ T) :
    height T (fun q => q.finish ≤ r.finish) = 2*r.finish := by
  unfold height
  rw [← mul_sum]
  exact congrArg ((2:ℚ)*·) (by simpa only [zero_add] using hc.balance r hr)

theorem upto_start (hr : r ∈ T) :
    height T (fun z => z.finish < r.finish) = 2*r.start := by
  have he : (T.filter fun z => z.finish ≤ r.finish) =
      insert r (T.filter fun z => z.finish < r.finish) := by
    ext z
    constructor
    · intro h
      obtain ⟨hz,hl⟩ := mem_filter.mp h
      rcases hc.ordered _ hz _ hr hl with h'|h'
      · exact mem_insert.mpr (.inl h')
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hz,h'.1.trans_lt r.positive⟩)
    · intro h
      rcases mem_insert.mp h with rfl|h
      · exact mem_filter.mpr ⟨hr,le_rfl⟩
      obtain ⟨hz,hl⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hz,hl.le⟩
  have hn : r ∉ T.filter fun z => z.finish < r.finish := fun h =>
    (lt_irrefl _) (mem_filter.mp h).2
  have hu := upto hc hr
  have h₁ : height T (fun z => z.finish ≤ r.finish) =
      ∑ z ∈ T with z.finish ≤ r.finish, 2*z.len := by
    apply sum_congr _ (fun _ _ => rfl)
    ext
    simp
  have h₂ : height T (fun z => z.finish < r.finish) =
      ∑ z ∈ T with z.finish < r.finish, 2*z.len := by
    apply sum_congr _ (fun _ _ => rfl)
    ext
    simp
  rw [h₁,he,sum_insert hn] at hu
  rw [h₂]
  linarith only [hu,show r.finish = r.start + r.len from rfl]

theorem paid (hA : Lower T A) (hr : r ∈ T) (ha : A r) : 2*r.finish ≤ height T A :=
  (upto hc hr).symm.trans_le (incl (fun _ hq h => hA _ hr _ hq h ha))

theorem spent (hA : Lower T A) (hr : r ∈ T) (ha : ¬A r) : height T A ≤ 2*r.start :=
  (incl (fun _ hq h => lt_of_not_ge fun hl => ha (hA _ hq _ hr hl h))).trans_eq
    (upto_start hc hr)

theorem paid_iff (hA : Lower T A) (hr : r ∈ T) : A r ↔ 2*r.start < height T A :=
  ⟨fun h => lt_of_lt_of_le (by linarith [r.positive]) (paid hc hA hr h),
    fun h => Classical.byContradiction fun hn => not_lt_of_ge (spent hc hA hr hn) h⟩

theorem initial_seg (hA : Lower T A) (hB : Lower T D') (hm : height T A ≤ height T D')
    (hr : r ∈ T) (ha : A r) : D' r :=
  (paid_iff hc hB hr).mpr (((paid_iff hc hA hr).mp ha).trans_le hm)

theorem last_era (hA : Lower T A) (hpos : 0 < height T A) :
    ∃ q ∈ T, A q ∧ height T A = 2*q.finish := by
  have hn : (T.filter A).Nonempty := by
    by_contra! he
    simp [height,he] at hpos
  obtain ⟨q,hq,hm⟩ := exists_max_image _ Era.finish hn
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
  exact ⟨q,h₁,h₂,le_antisymm
    ((incl (fun r hr ha => hm r (mem_filter.mpr ⟨hr,ha⟩))).trans_eq (upto hc h₁))
    (paid hc hA h₁ h₂)⟩

end
end R65.Public
