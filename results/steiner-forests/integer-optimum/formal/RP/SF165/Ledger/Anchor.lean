import RP.SF165.Ledger.Sizing
import RP.SF165.Ledger.Residual
import RP.SF167.LimitedGraph
namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Guard
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {U W J C : Finset V} {i j : Mask D} {d : D}
    [tune : Season.Precision] (a : Season.Scene g P F h Y T)


theorem injection (J : Finset V) :
    faithful (clip (a.pivot J)) (rows id (a.pureWords J)) := by
  intro i hi h₀
  funext d
  by_cases hd : g.target P F d=J
  · have hp : a.pureWords J ⊆ present g P F T a.cap J :=
      fun _ hj => a.maybe_member ((mem_filter.mp hj).2.1.1 J)
    apply (a.basis J).detects i (rows_mono id hp hi) _ d hd
    intro t ht
    simpa [clip,ht] using congrFun h₀ t
  exact off_tree (fun _ hj => (mem_filter.mp hj).2.2) hi hd

omit [DecidableEq D] in
theorem basic_last (hp : LastSeat g P F T J) : finalMask g P F T J ∈ a.pureWords J :=
  let h₁ := last_posted a.clock hp
  mem_filter.mpr ⟨h₁,(a.pool_basic (Season.Scene.pool_last hp)).2,last_private hp⟩

omit [DecidableEq D] in
theorem active (hi : i ∈ a.pureWords J) : Test.flag (a.pivot J) i := by
  obtain ⟨_,hc,he⟩ := mem_filter.mp hi
  exact a.pivots hc.1 (by rw [he];exact mem_singleton_self _)

omit [DecidableEq D] in
theorem on_owner (hi : i ∈ a.pureWords J) : Test.Local g P F J i :=
  fun _ h => private_name (mem_filter.mp hi).2.2 h

theorem distinct (hi : i ∈ a.pureWords J) (hj : j ∈ a.pureWords J) (hne : i ≠ j) :
    Test.differ (a.pivot J) i j := by
  by_contra he
  have hs : agrees (a.pivot J) i j := by
    intro d hd
    by_contra hn
    exact he ⟨d,hd,hn⟩
  have heq := (clip_eq _).mpr hs
  have hv : i-j ∈ rows id (a.pureWords J) :=
    Submodule.sub_mem _ (row_mem id hi) (row_mem id hj)
  exact hne (sub_eq_zero.mp (injection a J _ hv (by rw [map_sub,heq,sub_self])))

omit [DecidableEq D] in
theorem local_sum (hi : i ∈ a.pureWords J) (hj : j ∈ a.pureWords J) :
    Test.Local g P F J (i+j) := by
  intro d hd
  by_cases he : i d ≠ 0
  · exact on_owner a hi _ he
  exact on_owner a hj _ (by intro hn;apply hd;rw [Pi.add_apply,hn,not_ne_iff.mp he,zero_add])

omit [DecidableEq D] [Fintype D] tune in
theorem flag_split {R : Finset D} (h : Test.differ R i j) : Test.flag R (i+j) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨d,hd,?_⟩
  intro hu
  have hh := Binary.twice (j d)
  exact he (add_right_cancel ((show i d+j d=0 from hu).trans hh.symm))

omit [DecidableEq D] [Fintype D] tune in
theorem side {R : Finset D} (h : Test.flag R i) (j : Mask D) : Test.differ R j (i+j) := by
  obtain ⟨d,hd,he⟩ := h
  exact ⟨d,hd,fun hh => he (add_right_cancel (show i d+j d=0+j d from
    hh.symm.trans (zero_add _).symm))⟩

end
end R65.Ledger
