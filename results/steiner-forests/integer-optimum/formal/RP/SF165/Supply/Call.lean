import RP.SF165.Supply.Tariff
import RP.SF165.Supply.Exceptions

/-! Legality of the requested payments at every positive nonexceptional
occurrence. An ordinary root transit needs an actual used root path.
A priority double may instead use the full diameter test. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

open R67.Era (Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub profile profile_total classify)
open R67.Era.Season (Scene timely)
variable [q₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {L : Finset E} {α : Mask D → Bool} {z₀ : Finset V → ℚ} {o : Occ V E}

open R67.Era (count parent_part)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)

variable {a : Batch g P F h Y T s b full H}

structure Call (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (a : Batch g P F h Y T s b full H) : Prop where
  owner : a.carrier=tree g P F J
  early : ∀ i ∈ a.entries,c.early i J
  mode : ∀ i ∈ a.entries,full=false → enter c R s i
  printed : full=false → ∀ i ∈ a.entries,∀ k,b.packet i k=b.packet i center
  charging : a.slope=charge c R s full a.entries
  choice : a.alt=alter c R s full
  free : ∀ U,avoids g R U → a.clear U
  passes : full=true → ∀ U,0 < g.width (support F c.paths R) (tag U) → a.through U

theorem Plan.call
    (p : Plan g P h s b full H (tree g P F J) W L Y₀ S (alter c R s full) (charge c R s full S))
    (he : ∀ i ∈ S,c.early i J) (hm : ∀ i ∈ S,full=false → enter c R s i)
    (hp : full=false → ∀ i ∈ S,∀ k,b.packet i k=b.packet i center)
    (hi : Inside g R Y₀) (ht : full=true → R.image g.ask ⊆ Y₀) :
    Call c J R (p.pack c.clock) :=
  ⟨rfl,he,hm,hp,rfl,rfl,fun _ hx => p.clear c.clock hi hx,
    fun h _ hw => p.through c tree_sub (ht h) hw⟩

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem rate_width {k : R67.Price.SlotType → ℚ} {z : Bool}
    (hw : Dues.allowed z k) (hv : 0 < k (column c R U)) :
    g.width F (tag U) ≤ 2 ∧ k (column c R U) ≤ (g.width F (tag U):ℚ) ∧
      (1 < k (column c R U) → 0 < g.width (support F c.paths R) (tag U) ∨ z=true) := by
  have h₀ := hw.1.2
  have h₁ := hw.2.1.2
  have h₂ := hw.2.2.1.2
  unfold column classify at hv ⊢
  split at hv
  next h =>
    rw [ite_eq_left h,h,Nat.cast_one]
    exact ⟨by decide,h₀,fun he => (he.not_ge h₀).elim⟩
  next h =>
    rw [ite_eq_right h]
    split at hv
    next hh =>
      rw [ite_eq_left hh,hh,Nat.cast_ofNat]
      split
      next ht => exact ⟨le_rfl,h₁,fun _ => .inl ht⟩
      cases z
      · exact ⟨le_rfl,le_trans h₂ (by norm_num),fun he => (he.not_ge h₂).elim⟩
      exact ⟨le_rfl,h₂,fun _ => .inr rfl⟩
    exact (hv.ne hw.2.2.2.symm).elim

namespace Call
variable (u : Call c J R a)
include u

theorem preference (hf : full=false) : a.preferred :=
  fun _ hi => (u.mode _ hi hf).1.1

theorem at_row (hi : word g U ∈ a.entries) :
    a.slope U=Cfg.phys * tariffs c R s full (word g U) (column c R U) := by
  rw [u.charging,charge,ite_eq_left hi]

theorem eligible (ho : o ∈ book g T) (hi : letter g o ∈ a.entries)
    (hx : avoids g R o.2) (hpos : 0 < a.slope o.2) : a.Eligible o.2 := by
  let t := tariffs c R s full (letter g o)
  have hm := rates c a.market (a.publicRow hi) (u.mode _ hi)
  have he : a.slope o.2=Cfg.phys*t (column c R o.2) := u.at_row hi
  have h₀ : 0 < t (column c R o.2) :=
    pos_of_mul_pos_right (hpos.trans_eq he) phys_pos.le
  obtain ⟨h₁,h₂,h₃⟩ := rate_width hm.1 h₀
  have ht := at_book.mp ho
  have hw := same_width c ht.1 ht.2 (u.early _ hi).1 h₁
  refine ⟨u.free _ hx,by rw [u.owner,hw];exact h₁,?_,?_⟩
  · rw [he,u.owner,hw]
    exact mul_le_mul_of_nonneg_left h₂ phys_pos.le
  intro hv
  have hh : 1 < t (column c R o.2) :=
    lt_of_mul_lt_mul_left (by rw [mul_one];exact hv.trans_eq he :
      Cfg.phys*1 < Cfg.phys*t (column c R o.2)) phys_pos.le
  by_cases hf : full=false
  · exact .inr ⟨u.preference hf _ hi,.inr (u.preference hf)⟩
  have hf' : full=true := Bool.eq_true_of_not_eq_false hf
  rcases h₃ hh with hb|hz
  · exact .inl (u.passes hf' _ hb)
  rw [ite_eq_left hf'] at hz
  have ha : a.alt (letter g o)=true := u.choice.symm ▸ hz
  exact .inr ⟨(a.flexibleAt _ hi ha).2.1,.inl ha⟩

theorem whole (hi : i ∈ a.entries) :
    total (timesOf g T i) (fun o => a.slope o.2/Cfg.phys)=dues c R s full i := by
  rw [u.charging]
  exact charge_sum c a.market (a.eligible.trans a.law.listed) (u.mode _ hi) hi

theorem nonnegative (hi : i ∈ a.entries) : 0 ≤ dues c R s full i := by
  rw [←u.whole hi]
  exact total.nn fun _ _ => div_nonneg (a.floor _) phys_pos.le

end Call
end
end R65.Supply.Pins
