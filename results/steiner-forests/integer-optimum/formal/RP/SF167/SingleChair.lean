import RP.SF167.BaselinePay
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


omit [Fintype E] [DecidableEq D] tune in
theorem one_floor (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (i : Mask D) :
    singleTime g F T i ≤ flatRate g P F T key i := by
  have he : singleTime g F T i =
       ∑ b ∈ fiber (allSingle g F T) (g.word recordOf) i,Net.duration recordOf b := by
    have hp : (timesOf g T i).filter (fun b => weight g F b=1)=
        fiber (allSingle g F T) (g.word recordOf) i := by
      ext b
      simp only [timesOf,fiber,allSingle,Net.singles,Net.onlyOne_iff,mem_filter]
      change ((_ ∧ _) ∧ weight g F b=1) ↔ ((_ ∧ weight g F b=1) ∧ _)
      tauto
    simp only [singleTime,total,ite_mul,one_mul,zero_mul,←sum_filter,hp]
    rfl
  rw [he,flatRate,letterPay]
  apply le_add_of_nonneg_right
  apply le_max_of_le_left
  exact div_nonneg (sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (recordOf _).pos.le) (by norm_num)

omit [Fintype E] [DecidableEq D] in
theorem norm_floor (a : Scene g P F h Y T) (i : Mask D) :
    (-1)*singleTime g F T i + Price.w*nonSingle g F T i+
     Price.C*more g F T i ≤ total (timesOf g T i) (fun b => norm (weight g F b)) := by
  rw [singleTime,nonSingle,more,←total.scale,←total.scale,←total.scale,←total.add,←total.add]
  apply total.le
  intro b hb
  have hv := width_positive a (mem_times.mp hb).1
  generalize weight g F b=n at *
  rcases (by omega : n=1 ∨ n=2 ∨ 3≤n) with h|h|h
  · subst n;norm_num [one_norm]
  · subst n;norm_num [two_norm]
  refine le_trans ?_ (norm_monotone h)
  norm_num [show 2<n from h,show n≠1 by omega,norm]

def clean (i : Mask D) :=
  (-1+r*B.v i)*singleTime g F T i + Price.w*nonSingle g F T i +
    (B.move i-B.s i*B.v i)*g.publicTime P h i

theorem clean_bound (hi : i ∈ g.labels P h) :
    B.clean i + Price.C*more g F T i ≤ B.netRow key i := by
  have he := mul_le_mul_of_nonneg_left (one_floor key g P F T i) (mul_nonneg r_pos.le (B.nonneg _ hi))
  unfold clean netRow
  linarith only [he,norm_floor a i]

theorem pure_split (ho : owners g P F i={J}) :
    (∑ K,B.sentFunds R K i) =
    (if i ∈ young a J then B.youngPay R J i else 0) +
    (if i ∈ a.pureWords J then B.basicPay J i-
       (2*Price.omega₀*more g F T i+total (timesOf g T i) B.extraCash) else 0) := by
  have hh : ¬1<(owners g P F i).card := by rw [ho,card_singleton];exact lt_irrefl _
  have e (K) : B.sentFunds R K i =
      (if i ∈ young a K then B.youngPay R K i else 0) +
      (if i ∈ a.pureWords K then B.basicPay K i-
        (2*Price.omega₀*more g F T i+total (timesOf g T i) B.extraCash) else 0) := by
    have hz : total (timesOf g T i) (waiting a K)=0 := by
      apply sum_eq_zero
      intro b hb
      have ht : ¬stranded a K b := fun h => hh ((mem_times.mp hb).2 ▸ h.2.1)
      simp [waiting,ht]
    unfold sentFunds
    simp only [hz,mul_zero,openMixed,hh,false_and,and_false,ite_false,zero_mul,add_zero]
  rw [sum_eq_single_of_mem J (mem_univ _),e]
  intro K _ hn
  have hy : i ∉ young a K := fun he => hn (singleton_inj.mp
    (((mem_filter.mp he).2.1).symm.trans ho))
  have h₀ : i ∉ a.pureWords K := fun he => hn (singleton_inj.mp
    (((mem_filter.mp he).2.2).symm.trans ho))
  rw [e,ite_eq_right hy,ite_eq_right h₀,zero_add]

omit [Fintype E] [DecidableEq D] tune in
theorem nonnegative_more (i : Mask D) : 0 ≤ more g F T i :=
  total.nn fun _ _ => by split <;> norm_num

theorem more_eq (J : Finset V) (i : Mask D) : (B.counts R J i).many = more g F T i := by
  apply total.eq
  intro b hb
  have hv := width_positive a (mem_times.mp hb).1
  unfold classify weight
  unfold weight at hv
  split_ifs <;> first | rfl | omega | simp_all

end Brief
end
end R67.Era.Season.Scene
