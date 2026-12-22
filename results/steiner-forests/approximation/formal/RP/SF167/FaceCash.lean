import RP.SF167.FaceLabels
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


def faceDue (b : Occ V E) :=
  ∑ J ∈ faces g P F h T b,(B.phase J).positive
def facePool (b : Occ V E) :=
  ∑ J ∈ faces g P F h T b,((B.phase J).positive+Price.R*(B.phase J).y)
def earlyDue (b : Occ V E) :=
  ∑ J ∈ future g P F h T b,2*(B.phase J).positive/3
def extraTime (b : Occ V E) := ∑ J ∈ activeSites g P F h T b,(B.phase J).x

theorem pool_nn (b) : B.faceDue b ≤ B.facePool b := by
  apply sum_le_sum
  intro J _
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num [Price.R,quoteCap]) (B.timing J).y)
theorem face_nn (b) : 0 ≤ B.faceDue b := sum_nonneg fun _ _ => (B.timing _).pos
theorem extra_time_nn (b) : 0 ≤ B.extraTime b := sum_nonneg fun _ _ => (B.timing _).x
theorem due_cap (b) : B.faceDue b ≤ (j₀ a b:ℚ)*Price.K := by
  have hh := sum_le_sum (s:=faces g P F h T b) fun J _ => (B.timing J).cap
  rwa [sum_const,nsmul_eq_mul] at hh

theorem next_cap (b) : B.earlyDue b ≤ 2*(e₀ a b:ℚ)*Price.K/3 := by
  have hh := sum_le_sum (s:=future g P F h T b) fun J _ => (B.timing J).cap
  rw [sum_const,nsmul_eq_mul] at hh
  unfold earlyDue e₀
  simp only [div_eq_mul_inv,←sum_mul,←mul_sum]
  linarith only [hh]

theorem collected (hm : mixed g P F (letter g b))
    (hs : b ∈ allMixed g P F T) (hw : weight g F b ≤ 3) :
    portion g P F h T a.paths b*B.facePool b ≤ B.extraCash b := by
  let q := portion g P F h T a.paths b
  have hn := (at_tilt g P F h T a.paths b).1.le
  have hu : (payees g P F h T a.paths b) ⊆ g.labels P h := by
    intro i hi
    exact (source_name a.clock (mem_filter.mp hi).2).choose_spec.2.2.2.1
  let f := fun i => if receiver g P F h T a.paths b i then q*B.v i else 0
  have hh : B.extraCash b = r*∑ i ∈ payees g P F h T a.paths b, f i := by
    unfold extraCash receiptValue
    apply congrArg (r*·)
    symm
    apply sum_subset hu
    intro i _ hi
    simp only [payees,mem_filter,mem_univ,true_and] at hi
    exact ite_eq_right hi
  rw [hh,exact_payees a hm hs hw,sum_image (face_labels a),facePool,mul_sum,mul_sum]
  apply sum_le_sum
  intro J hj
  have hp := mul_le_mul_of_nonneg_left (B.value_at (at_face.mp hj).2.2) hn
  dsimp only [f,q]
  rw [ite_eq_left (face_cash a hs hw hj)]
  linarith only [hp]

def twoShare (_a : Scene g P F h Y T) (b : Occ V E) :=
  ((Price.doubleShare (faces g P F h T b).card (decide (weight g F b≠2))):ℚ)/2

omit [Fintype E] [DecidableEq D] in
theorem share_bounds (a : Scene g P F h Y T) (b : Occ V E) :
    0 ≤ twoShare a b ∧ twoShare a b ≤ 1 := by
  unfold twoShare Price.doubleShare
  split_ifs <;> norm_num

theorem pair_collect (hb : b ∈ book g T) (hm : mixed g P F (letter g b)) :
    twoShare a b*B.facePool b ≤ B.extraCash b := by
  by_cases hw : weight g F b=2
  · have he := (pair_at a hb hm).mpr hw
    have hs := (pair_to_mixed he).1
    refine le_trans (mul_le_mul_of_nonneg_right ?_
      ((B.face_nn b).trans (B.pool_nn b))) (B.collected hm hs (by omega))
    rw [portion,ite_eq_left hs,ite_eq_left he,exact_payees a hm hs (by omega),
      card_image_of_injOn (face_labels a)]
    simp only [twoShare,Price.doubleShare,hw,ne_eq,not_true_eq_false,decide_false,
      Bool.false_or,beq_iff_eq]
    split_ifs <;> norm_num
    omega
  have ho : twoShare a b=0 := by simp [twoShare,Price.doubleShare,hw]
  rw [ho,zero_mul]
  exact B.extras_ge b

theorem triple_collect (hb : b ∈ book g T) (hm : mixed g P F (letter g b))
    (hn : nc g P F b=3) (hw : weight g F b=3) :
    B.faceDue b ≤ B.extraCash b+(m₀ g P F b:ℚ)*Price.K/3 := by
  have hs := (separate_at a hb hm).mpr (hn.trans hw.symm)
  have hd : b ∉ allPairs g P F T (word g b.2) :=
    fun h => by have := (pair_at a hb hm).mp h;omega
  have hc := B.collected hm hs hw.le
  rw [portion,ite_eq_left hs,ite_eq_right hd] at hc
  have hm := Nat.cast_le (α:=ℚ) |>.mpr (site_counts a hb).2.1
  linarith only [hc,B.pool_nn b,B.due_cap b,mul_le_mul_of_nonneg_right hm Price.c0.le]

end Brief
end
end R67.Era.Season.Scene
