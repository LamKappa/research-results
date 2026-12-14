import Param.Choose
import Param.Outcomes
import Param.Upper
import OBP.Lower

/-! Theorem 7, stated for every positive real size promise. At reciprocal
endpoints r is the denominator, with the original 16/7 branch above 1/3. -/
namespace OBP.Param

variable {η p R : ℝ} {r : ℕ}

theorem small_lower (A : Online) (band : Band r η) (hp : p < ratio r)
    (C : ℝ) (m : ℕ) : WinAt A η p C m := by
  obtain ⟨M,hm,hM,stop,start⟩ := choose_stock η hp C m
  obtain ⟨d,hρ,hgrid⟩ := choose_grid band hp M
  exact runAdversary A d.bounds d.phases d.pack hρ d.one_grid hgrid hm hM stop (start d)

theorem lower (hc : Curve η R) : Lower η R := by
  intro A p C m hp
  have win : WinAt A.total η p C m := by
    rcases hc with ⟨h,rfl⟩|⟨r,h,rfl⟩
    · exact above_third A.total η p C m h hp
    · exact small_lower A.total h hp C m
  obtain ⟨xs,hv,hs,ho,hcost⟩ := win
  have hxs : Input η xs := ⟨hv,hs⟩
  rw [A.total_cost hxs] at hcost
  exact ⟨xs,hxs,ho,hcost⟩

theorem necessary (hc : Curve η R) {A : Policy η} {C : ℝ} (h : A.bound p C) : R ≤ p := by
  by_contra! hp
  obtain ⟨xs,hv,_,he⟩ := lower hc A p C 1 hp
  exact he.not_ge (h xs hv)

theorem sufficient (hc : Curve η R) {A : Policy η} (h : A.First) (hp : R ≤ p) :
    A.bound p 0 := by
  intro xs hv
  have nn : 0 ≤ R-1 := by
    rcases hc with ⟨_,rfl⟩|⟨r,band,rfl⟩
    · norm_num
    · linarith [ratio_gt band.1]
  linarith only [(upper hc).2 A h xs hv,
    mul_le_mul_of_nonneg_left (opt_pack hv.1).volume nn,
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (opt xs))]

theorem sharp (hc : Curve η R) : Exact η R where
  upper := upper hc
  lower := lower hc
  absolute _ :=
    ⟨fun ⟨_,h⟩ => necessary hc h, fun hp => ⟨_,sufficient hc (restrict_first η) hp⟩⟩
  asymptotic _ :=
    ⟨fun ⟨_,_,h⟩ => necessary hc h, fun hp => ⟨_,0,sufficient hc (restrict_first η) hp⟩⟩
  first _ hf _ :=
    ⟨⟨necessary hc,sufficient hc hf⟩,
      ⟨fun ⟨_,h⟩ => necessary hc h, fun hp => ⟨0,sufficient hc hf hp⟩⟩⟩

theorem parametric : Classification :=
  fun _ hp _ => ⟨curve_unique hp,fun _ h => sharp h⟩

theorem formula (hp : 0 < η) (hu : η ≤ 1) :
    Exact η (ratio (max 2 ⌊1/η⌋₊)) :=
  (parametric η hp hu).2 _ (curve_formula hp)

theorem third : Exact (1/3) (29/13) := by
  apply sharp
  exact .inr ⟨3,by norm_num [Band],by norm_num [ratio]⟩

end OBP.Param
