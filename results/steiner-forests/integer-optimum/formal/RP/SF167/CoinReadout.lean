import RP.SF167.MaskPlan
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}

variable {go : Bool}

theorem bright_rate (hl : Pricing.priority g P h (finalMask g P F T J)=true)
    (hi : i ∈ forced a J) :
    (fair D).avg (fun u => oddVal i (B.singleMask R J go u))=1 := by
  simp only [oddVal,B.reads R hl hi,oneBit,one_ne_zero,ite_false]
  exact Mass.const ..

theorem basic_fair (hJ : chosenLast g P F h T J) (hi : i ∈ otherBasic a J)
    (hc : ∀ j ∈ forced a J,j ≠ finalMask g P F T J → i (B.start J j)=0) :
    (fair D).avg (fun u => oddVal i (B.singleMask R J go u))=1/2 := by
  obtain ⟨hne,hp⟩ := mem_erase.mp hi
  obtain ⟨d,hd⟩ := Net.activeD_nonempty a.history (mem_filter.mp hp).1
  have hn : i≠0 := fun hx => (mem_filter.mp hd).2 (congrFun hx d)
  exact Readout.unbiased hc (live_first hJ)
    (Readout.probe (a.log_bound J) hp (head_basic hJ) hn hne _) _

theorem active_read (hi : i ∈ B.activate R J go) (u : Mask D) :
    pair i (B.singleMask R J go u) = 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := B.activation_ok R hi
  rw [singleMask,Readout.radical (A:=forced a J) u (fun _ hj => (B.name_active (mem_filter.mp hj).1).1)
    (fun d hd => (mem_filter.mp hi).2.2.2 d (R.includes _ hd))]
  apply Readout.first_hit hi h₃
  intro j hj hn
  obtain ⟨h₄,h₅,h₆⟩ := B.activation_ok R hj
  have hp := B.law.listed h₁
  have hq := B.law.listed h₄
  by_contra he
  exact hn (Net.exclusive a.history hq hp ((Pricing.preferred a.history hq).mp h₅)
    ((Pricing.preferred a.history hp).mp h₂) h₆ he)

theorem origin (u : Mask D) (he : e ∈ B.contracted R J go u) :
    e ∈ F ∧ ((∃ d ∈ a.pivot J,a.paths e d ≠ 0) ∨
      ∃ j ∈ B.activate R J go,a.paths e (B.firstName j) ≠ 0) := by
  have hh := mem_filter.mp he
  exact ⟨hh.1,Readout.supported (A:=forced a J) (f:=B.start J) (R:=a.pivot J)
    (fun _ hi => (B.name_active (mem_filter.mp hi).1).1) u hh.2⟩

theorem in_tree (go : Bool) (u : Mask D) :
    B.contracted R J go u ⊆ tree g P F J := by
  intro e he
  obtain ⟨he,h₀|h₀⟩ := B.origin R u he
  · obtain ⟨d,hd,hx⟩ := h₀
    exact mem_filter.mpr ⟨he,(g.owned a.minimal a.routing he hx).symm.trans ((a.basis J).owns _ hd)⟩
  obtain ⟨i,hi,hx⟩ := h₀
  have ho := (mem_filter.mp (mem_filter.mp hi).1).2.1
  exact mem_filter.mpr ⟨he,(g.owned a.minimal a.routing he hx).symm.trans
    (private_name ho (B.activation_ok R hi).2.2)⟩

theorem without (u : Mask D) :
    B.contracted R J false u ⊆ B.trunk R J := by
  intro e he
  obtain ⟨h₀,⟨d,hd,hx⟩|⟨i,hi,_⟩⟩ := B.origin R u he
  · exact mem_filter.mpr ⟨h₀,d,R.includes J hd,hx⟩
  exact (Bool.false_ne_true (mem_filter.mp hi).2.1).elim

theorem rank_price (go : Bool) (u : Mask D)
    (hs : 0 < (B.phase J).y) :
    p*B.reward (finalMask g P F T J) ≤ p*g.bill (B.contracted R J go u)+B.tol := by
  obtain ⟨h₁,h₂⟩ := B.shrink_ok hs
  let H := finalMask g P F T J
  let m := B.singleMask R J go u
  let Z : Bid E D := ⟨B.contracted R J go u,{m},{H}⟩
  have h₃ : pair H m ≠ 0 := ne_zero_of_eq_one (B.reads R h₂ (live_first h₁) u)
  have hv : Bid.certified g P Z := by
    refine ⟨?_,?_⟩
    · intro z hz
      rw [show z = m from mem_singleton.mp hz]
      exact g.support_join a.routing m
    intro x hx h₀
    change x ∈ rows id {H} at hx
    rw [Binary.singleton] at hx
    rcases Binary.unique_span hx with h|h
    · exact h
    subst x
    exact (h₃ (congrFun h₀ ⟨m,mem_singleton_self _⟩)).elim
  have hc : Z.claim ⊆ g.labels P h := singleton_subset_iff.mpr (mem_filter.mp (head_basic (a:=a) h₁)).1
  have hb := B.miss hv hc ((dim_rows_le ..).trans (by simp [Z]))
  simpa only [Z,H,card_singleton,Nat.cast_one,one_mul,sum_singleton,reward] using hb

end Brief
end
end R67.Era.Season.Scene
