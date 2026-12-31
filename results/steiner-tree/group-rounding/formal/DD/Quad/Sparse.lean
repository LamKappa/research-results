import DD.Quad.Small
import DD.Quad.Bill
namespace DD.Four
open DD.Clock DD.Price Finset
noncomputable section

set_option maxHeartbeats 750000
theorem first_clip : 1/10 + 4/3*(I (77/50)-δ) ≤ low strong (2/5) := by
  norm_num [low,strong,prism,arg,F,I,δ,d2x1,d3x1,d4x1,s]
  linarith only [d7x5.2,d12x5.1,d8x5.1,d13x5.2,d77x50.2]

theorem second_clip : 1/10 + 4/3*(I (37/25)-δ) ≤ low strong (23/50) := by
  norm_num [low,strong,prism,arg,F,I,δ,d2x1,d3x1,d4x1,s]
  linarith only [d34x25.2,d59x25.1,d77x50.1,d127x50.2,d37x25.2]

theorem third_clip : 1/10 + 4/3*(Imax-δ) ≤ low strong (13/25) := by
  norm_num [low,strong,prism,arg,F,Imax,δ,d2x1,d3x1,d4x1,s]
  linarith only [d33x25.2,d58x25.1,d37x25.1,d62x25.2]

theorem weak_clip : 524/10000 < low weak (2/5) := by
  norm_num [low,weak,prism,arg,F,d3x1,d4x1,d5x1,s]
  linarith only [d12x5.2,d17x5.1,d13x5.1,d18x5.2]

theorem weak_discount {M : ℝ} (l : 69/50 ≤ M) (r : M ≤ 7/4) :
    weak.need M ≤ G 2 * (2-M) := by
  unfold Row.need weak
  dsimp only
  have t := (θ_bounds M).2
  have m := G2.1
  rcases le_total (33/20) M with a|a
  · have d := chord_bound (by norm_num) (by norm_num) mass165.le a
      (by linarith) (by norm_num)
    linarith only [d,t,weak_ge25,
      mul_le_mul_of_nonneg_right m.le (show 0 ≤ 2-M-1/4 by linarith),r]
  · have d := Δ_bound l
    rw [max_eq_right (by linarith : (0:ℝ) ≤ 2-M)] at d
    linarith only [d,t,weak_ge35,
      mul_le_mul_of_nonneg_right m.le (show 0 ≤ 2-M-35/100 by linarith),a]

theorem strong_shift {u M : ℝ} (hu : 0 < u) (h : u ≤ 2) (le : u ≤ M) :
    strong.need M ≤ 1/10 + 4/3*(I u - δ) := by
  have d := Δ_mono hu le
  have b : δ ≤ I u := I_two ▸ I_decreasing hu h
  rw [show Δ u = I u-δ from max_eq_right (sub_nonneg.mpr b)] at d
  unfold Row.need strong
  dsimp only
  linarith only [d,(θ_bounds M).2]

theorem strong_clamp {M : ℝ} (l : 69/50 ≤ M) :
    strong.need M ≤ 1/10 + 4/3*(Imax-δ) := by
  have h : Δ M ≤ Imax-δ := max_le (by norm_num [Imax,δ,s]) (sub_le_sub_right (max_mass l) _)
  unfold Row.need strong
  dsimp only
  linarith only [h,(θ_bounds M).2]

theorem weak_shift {M : ℝ} (l : 7/4 ≤ M) :
    weak.need M ≤ low weak (2/5) := by
  have d := Δ_mono (by norm_num) l
  have b : δ ≤ I (7/4) := I_two ▸ I_decreasing (by norm_num) (by norm_num : (7/4:ℝ) ≤ 2)
  rw [show Δ (7/4) = I (7/4)-δ from max_eq_right (sub_nonneg.mpr b)] at d
  apply le_trans _ weak_clip.le
  change (4:ℝ)/3*Δ M+36/1000*θ M ≤ _
  linarith only [d,weak_four,(θ_bounds M).2]

variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V} {x : ι → ℝ}
    {A X : Finset V} {a b c d : V}
def LowTriple (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) (A B : Finset V)
    (m : ℝ) :=
  ∀ t u, 0 ≤ t → u ≤ 2-m → q t * core u t ≤ avg J G x t A (clear B) - q t^4

theorem small_from (h : Twig.Rates J G x A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) : LowTriple J G x A {a,b,c,d} (mu J G x {a,b,c}) :=
  fun _ _ ht u => rare_point h ha hb hc hd u ht

theorem small_integral {m u : ℝ} (h : LowTriple J G x A X m)
    {r : Row} (g : r.Good) (hu : u ≤ 1) (l : u ≤ 2-m)
    {z : ℝ} (area : Area 0 cut (net r J G x A X) z) :
    low r u ≤ z :=
  (core_area r g hu).le area cut_pos.le
    (fun t ht _ => mul_le_mul_of_nonneg_left (h t u ht l) (decay_pos ..).le)

theorem sparse_strong {m M : ℝ} (h : LowTriple J G x A X m)
    (lowM : 69/50 ≤ M) (enough : m ≤ M) (small : m ≤ 8/5)
    {z : ℝ} (area : Area 0 cut (net strong J G x A X) z) :
    strong.need M ≤ z := by
  rcases le_total (77/50) m with l|l
  · exact (strong_shift (by norm_num) (by norm_num) (l.trans enough)).trans
      (first_clip.trans (small_integral h goodStrong (by norm_num) (by linarith) area))
  rcases le_total (37/25) m with l'|l'
  · exact (strong_shift (by norm_num) (by norm_num) (l'.trans enough)).trans
      (second_clip.trans (small_integral h goodStrong (by norm_num) (by linarith) area))
  exact (strong_clamp lowM).trans
    (third_clip.trans (small_integral h goodStrong (by norm_num) (by linarith) area))

theorem sparse_weak {m M : ℝ} (h : LowTriple J G x A X m)
    (l : 7/4 ≤ M) (small : m ≤ 8/5)
    {z : ℝ} (area : Area 0 cut (net weak J G x A X) z) :
    weak.need M ≤ z :=
  (weak_shift l).trans (small_integral h goodWeak (by norm_num) (by linarith) area)
end
end DD.Four
