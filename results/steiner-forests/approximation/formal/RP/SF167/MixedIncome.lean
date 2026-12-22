import RP.SF167.MixedTouches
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
variable (D₀ : Comparison a cfg) (key : Mask D → D)


def splitPart (g : Net V E D) (P F : Finset E) (b : Occ V E) :=
  if nc g P F b=weight g F b then (1:ℚ)/3 else 0
def doublePart (g : Net V E D) (F : Finset E) (b : Occ V E) :=
  if weight g F b=2 then (1:ℚ) else 0

omit [Fintype E] [DecidableEq D] in
theorem split_floor (a : Scene g P F h Y T) (hm : mixed g P F i) :
    total (timesOf g T i) (splitPart g P F) ≤ flatRate g P F T key i := by
  rw [flatRate,letterPay]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => (recordOf _).pos.le)
    (le_max_of_le_left ?_)
  have hp : (timesOf g T i).filter (fun b => nc g P F b=weight g F b)=
      fiber (allMixed g P F T) (g.word recordOf) i := by
    ext b
    simp only [mem_filter,mem_times,fiber]
    refine ⟨fun h => ⟨(separate_at a h.1.1 (h.1.2.symm ▸ hm)).mpr h.2,h.1.2⟩,
      fun h => ⟨⟨(mem_filter.mp h.1).1,h.2⟩,count_owners a.clock a.minimal h.1⟩⟩
  simp only [total,splitPart,ite_mul,zero_mul,←sum_filter,hp,gross]
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<4),sum_mul]
  apply sum_le_sum
  intro b _
  change (1:ℚ)/3*b.1.len*4 ≤ 4/3*b.1.len
  exact le_of_eq (by ring)

omit [Fintype E] [DecidableEq D] in
theorem double_floor (a : Scene g P F h Y T) (hm : mixed g P F i)
    (hi : i ∈ g.labels P h) (hk : Latest g P h key) (hp : Pricing.priority g P h i=true) :
    total (timesOf g T i) (fun b => doublePart g F b-Pricing.fraction g P h i) ≤
      flatRate g P F T key i := by
  rw [total.sub,total.amount a.clock,Pricing.exposure_time hi hp,
    ←pointer_cost a.clock a.history hk (Net.label_ne a.history hi),add_sub_cancel_right,
    flatRate,letterPay]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => (recordOf _).pos.le)
    (le_max_of_le_right ?_)
  have he : (timesOf g T i).filter (fun b => weight g F b=2) = allPairs g P F T i := by
    ext b
    rw [mem_filter,mem_times]
    constructor
    · rintro ⟨⟨hb,rfl⟩,hw⟩
      exact (pair_at a hb hm).mpr hw
    intro hb
    obtain ⟨hu,hj⟩ := pair_to_mixed hb
    have ht := (mem_filter.mp hu).1
    have hj' : letter g b=i := hj
    subst i
    exact ⟨⟨ht,rfl⟩,(pair_at a ht hm).mp hb⟩
  simp only [total,doublePart,ite_mul,zero_mul,one_mul,←sum_filter,he]
  exact le_rfl

def held (i : Mask D) := if (owners g P F i).card=2 then B.back i else 0
def refundPart (i : Mask D) (b : Occ V E) :=
  (B.v i-B.held i)*splitPart g P F b+
    B.held i*(doublePart g F b-Pricing.fraction g P h i)
theorem held_ok (hi : i ∈ g.labels P h) :
    0≤B.held i ∧ B.held i≤B.v i ∧ (0<B.held i → Pricing.priority g P h i=true) := by
  unfold held
  split
  · refine ⟨(B.range hi).1,(B.range hi).2.1,fun ht => ?_⟩
    have he : B.kind i=.priority := by
      by_contra hn
      exact ht.ne' ((B.price_ok hi).range.2.2.2.1 hn)
    rw [←B.pref,he];rfl
  exact ⟨le_rfl,B.nonneg _ hi,fun h => False.elim (lt_irrefl _ h)⟩

theorem rate_floor (hm : mixed g P F i) (hi : i ∈ g.labels P h) (hk : Latest g P h key) :
    total (timesOf g T i) (B.refundPart i) ≤ B.v i*flatRate g P F T key i := by
  obtain ⟨h₁,h₂,h₃⟩ := B.held_ok hi
  unfold refundPart
  rw [total.add,total.scale,total.scale]
  have hs := mul_le_mul_of_nonneg_left (split_floor key a hm) (sub_nonneg.mpr h₂)
  rcases h₁.eq_or_lt with he|he
  · rw [←he] at hs ⊢
    linarith only [hs]
  linarith only [hs,mul_le_mul_of_nonneg_left (double_floor key a hm hi hk (h₃ he)) h₁]

end Brief
end
end R67.Era.Season.Scene
