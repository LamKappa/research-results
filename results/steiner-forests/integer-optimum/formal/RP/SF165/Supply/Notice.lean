import RP.SF165.Supply.Purse
import RP.SF165.Ledger.Binding

/-! A common threshold on a full-list table. The same selected set
covers both the active early offers and the inactive singles,
including the untimely single of an unknown mixed row. -/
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

def firstEarly (c : Scene g P F h Y T) (R : Finset D) (s : Mask D → ℚ)
    (z : Mask D → Rate.Action) (i : Mask D) :=
  (z i).allow*fullDues c R s i+(Cfg.Q-(z i).hazard)*(span c R i).single

def firstWait (c : Scene g P F h Y T) (J : Finset V)
    (z : Mask D → Rate.Action) (i : Mask D) :=
  (Cfg.Q-(z i).hazard)*total (timesOf g T i) (waiting c J)

def first (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (s : Mask D → ℚ)
    (z : Mask D → Rate.Action) :=
  (∑ i ∈ young c J,firstEarly c R s z i) + ∑ i ∈ g.labels P h,firstWait c J z i

def earlyAt (c : Scene g P F h Y T) (R : Finset D) (s : Mask D → ℚ)
    (z : Mask D → Rate.Action) (v : ℚ) (i : Mask D) :=
  (if v ≤ (z i).allow then fullDues c R s i else 0)+
  if (z i).hazard < v then (span c R i).single else 0

def waitAt (c : Scene g P F h Y T) (J : Finset V)
    (z : Mask D → Rate.Action) (v : ℚ) (i : Mask D) :=
  if (z i).hazard < v then total (timesOf g T i) (waiting c J) else 0

def valueAt (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (s : Mask D → ℚ)
    (z : Mask D → Rate.Action) (v : ℚ) :=
  (∑ i ∈ young c J,earlyAt c R s z v i) + ∑ i ∈ g.labels P h,waitAt c J z v i

def take (z : Mask D → Rate.Action) (v : ℚ) (_ : Finset V) (i : Mask D) :=
  v ≤ (z i).allow

omit [QCode V] [QCode E] [QCode D] prec₀ in
theorem present (hz : Ledger.Pays g P h b s z) (hv : 0 < v)
    (hi : i ∈ g.labels P h) (he : v ≤ (z i).allow) : i ∈ b.enabled := by
  by_contra hn
  obtain ⟨_,_,_,_,_,_,_,hmiss⟩ := (hz.money _ hi).authorize
  exact (hv.trans_le he).ne' (hmiss (by simp [Ledger.missing,hn]))

omit [QCode V] [QCode E] [QCode D] prec₀ in
theorem untouched (hz : Ledger.Pays g P h b s z)
    (hi : i ∈ g.labels P h) (hj : j ∈ g.labels P h)
    (he : i ∈ b.enabled) (ha : v ≤ (z i).allow) (hf : (z j).hazard < v)
    (k : Width) : j (b.packet i k)=0 := by
  by_contra hn
  have harc : Ledger.arc g P h b i j := .inr (.inr ⟨he,.inl ⟨_,Pouch.has ..,hn⟩⟩)
  exact hf.not_ge (ha.trans (hz.compatible _ hi _ hj harc).2)

namespace Funds
variable (u : Ordinary c s b N) (hz : Ledger.Pays g P h b s z)
    {p₀ : (u.orderBook .full (take z v) J).State}
    (m : Credit c J (N J) (u.orderBook .full (take z v) J) p₀ I)
include m hz

omit m in
theorem unclaimed (hi : i ∈ g.labels P h) (hf : (z i).hazard < v) :
    ∀ j ∈ (u.orderBook .full (take z v) J).entries,∀ k, i (b.packet j k)=0 := by
  intro j hj k
  obtain ⟨hy,he,ha,_⟩ := Pins.Ordinary.on_shelf.mp hj
  exact untouched hz (mem_filter.mp hy).1 hi he ha hf k

theorem early (hv : 0 < v) (hi : i ∈ young c J) :
    earlyAt c (N J) s z v i ≤ m.amount i := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  have hh := (hz.money _ h₁).authorize.2.1
  unfold earlyAt
  split
  next hx =>
    rw [ite_eq_right (not_lt.mpr (hx.trans hh)),add_zero]
    apply m.full_row rfl hi
    intro hr _
    exact Pins.Ordinary.on_shelf.mpr ⟨hi,present hz hv h₁ hx,hx,by intro h;contradiction,hr⟩
  rw [zero_add]
  split
  next hf => exact m.protected_single h₂ (unclaimed u hz h₁ hf)
  exact m.amount_nn _

theorem untimely (hi : i ∈ g.labels P h) (_hn : ¬c.early i J) :
    waitAt c J z v i ≤ m.amount i := by
  unfold waitAt
  split
  next hf =>
    apply le_add_of_le_of_nonneg _ (m.wages_nn _)
    apply total.le
    intro o ho
    obtain ⟨hb,hl⟩ := mem_times.mp ho
    unfold waiting
    split
    next hw =>
      by_cases hx : Pins.avoids g (N J) o.2
      · have hh : weight g (u.orderBook .full (take z v) J).carrier o=1 := hw.2.2
        have hc := (u.orderBook .full (take z v) J).untouched p₀ m.sub
          (m.free _ hx) (fun d hd => (notMem_empty d hd).elim) hb hh
          (fun j hj k => by rw [hl];exact unclaimed u hz hi hf j hj k)
        exact hc.trans (le_add_of_nonneg_right (Pins.extra_nn ..))
      exact (by norm_num : (1:ℚ)≤2).trans (m.limit hb hw.1 (fun h => hx h.1))
    exact m.value_nn _
  exact m.amount_nn _

theorem collect (hv : 0 < v) :
    valueAt c J (N J) s z v ≤ (u.orderBook .full (take z v) J).income p₀ I +
      total (book g T) (Pins.extra c J (N J) ∅) := by
  rw [valueAt,young,sum_filter,←sum_add_distrib]
  apply le_trans _ m.summed
  apply sum_le_sum
  intro i hi
  split
  next hE =>
    have he : total (timesOf g T i) (waiting c J)=0 := by
      apply sum_eq_zero
      intro o ho
      have he' : c.early (letter g o) J := (mem_times.mp ho).2.symm ▸ hE
      have hn : ¬stranded c J o := by
        intro h
        have ht := h.2.1
        rw [he'.1,card_singleton] at ht
        exact lt_irrefl _ ht
      simp [waiting,hn]
    simpa [waitAt,he] using early u hz m hv (mem_filter.mpr ⟨hi,hE⟩)
  next hn =>
    rw [zero_add]
    exact untimely u hz m hi hn

end Funds

variable [Fintype E] [Nonempty V]
theorem perThreshold (u : Ordinary c s b N) (hz : Ledger.Pays g P h b s z)
    (hτ : 0≤τ) (hd : Denied g P h s τ b .full)
    (hO : O.card ≤ Grades.groups Grades.seats)
    (hB : B ⊆ g.labels P h) (hm : Port.Resolves (O.biUnion N) B) (hv : 0 < v) :
    gross g P h s B + (∑ J ∈ O,valueAt c J (N J) s z v) ≤
      (∑ J ∈ O,capital c J τ)+(B.card:ℚ)*τ/Cfg.phys :=
  u.compare rfl hτ hd hO hB hm (take z v) _ (fun _ _ _ m => Funds.collect u hz m hv)

end
end R65.Supply.Period
