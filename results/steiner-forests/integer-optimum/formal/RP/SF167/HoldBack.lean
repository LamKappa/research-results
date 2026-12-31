import RP.SF167.NotTaken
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


def senior (m : Mode) (J : Finset V) (i : Mask D) (b : Occ V E) :=
  (if letter g b=i then B.income R m J b.2 else 0) +
  (if m=.first ∧ i ≠ letter g b ∧ letter g b (B.firstName i) ≠ 0 then 1 else 0)

theorem senior_pos (hb : b ∈ book g T) (m : Mode) (J : Finset V) (i : Mask D) :
    0 ≤ B.senior R m J i b := by
  unfold senior
  apply add_nonneg
  · split
    · exact (B.bounded R (listed a.clock hb) J m).1
    exact le_rfl
  split <;> norm_num

theorem senior_total (hi : i ∈ B.chosen R m J) :
    total (book g T) (B.senior R m J i) ≤ B.s i*g.publicTime P h i := by
  have he := B.price_total R hi
  refine le_trans ?_ he
  rw [show B.senior R m J i = fun b =>
      (if letter g b=i then B.income R m J b.2 else 0) +
      (if m=.first ∧ i ≠ letter g b ∧ letter g b (B.firstName i) ≠ 0 then 1 else 0) from rfl,
      total.add,total.within,B.rate_total R (mem_filter.mp hi).1]
  let f := fun j : Mask D => if m=.first ∧ i≠j ∧ j (B.firstName i) ≠ 0 then (1:ℚ) else 0
  apply add_le_add le_rfl
  rw [total.row a.clock f]
  by_cases hm : m=.first
  · subst m
    have h₁ := (B.chosen_ok R hi)
    have hx := Pricing.other_mentions a.history (mem_filter.mp hi).1 (h₁.2.1 rfl)
      (B.law.marks _ h₁.1 center)
    simpa only [f,true_and,Stats.debit,ite_true,ite_mul,zero_mul,one_mul,← sum_filter,firstName]
      using hx
  simp [Stats.debit,f,hm]

variable {I : Finset (Mask D)} {primary : Bool} {run : Finset V → Bool}
def pending (m : Mode) (J : Finset V) (I : Finset (Mask D)) (b : Occ V E) :=
  ∑ i ∈ I,B.senior R m J i b

theorem pending_pos (hb : b ∈ book g T) (m : Mode) (J : Finset V) (I : Finset (Mask D)) :
    0 ≤ B.pending R m J I b := sum_nonneg fun i _ => B.senior_pos R hb m J i

theorem reserved (hb : b ∈ book g T) (m : Mode) (J : Finset V) (hi : letter g b ∈ I) :
    B.income R m J b.2 ≤ B.pending R m J I b := by
  apply le_trans _ (single_le_sum (f:=fun i => B.senior R m J i b)
    (fun i _ => B.senior_pos R hb m J i) hi)
  simp [senior]

theorem outside (hb : b ∈ book g T) (hi : i ∈ I) (hne : i≠letter g b)
    (hd : letter g b (B.firstName i) ≠ 0) (J : Finset V) :
    1 ≤ B.pending R .first J I b := by
  apply le_trans _ (single_le_sum (f:=fun j => B.senior R .first J j b)
    (fun j _ => B.senior_pos R hb .first J j) hi)
  simp [senior,hne,hne.symm,hd]

theorem hold_price (hi : I ⊆ B.chosen R m J) :
    p*total (book g T) (B.pending R m J I) ≤
      (∑ i ∈ I,prizes g P h B.s B.tol i)+I.card*B.tol := by
  apply le_trans _ (B.sum_prize I)
  apply mul_le_mul_of_nonneg_left _ p_pos.le
  rw [show B.pending R m J I=(fun b => ∑ i ∈ I, B.senior R m J i b) from rfl,
    total.all]
  exact sum_le_sum fun _ h => B.senior_total R (hi h)
end Brief
end
end R67.Era.Season.Scene
