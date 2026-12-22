import RP.SF167.EarlyCapacity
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


def more (g : Net V E D) (F : Finset E) (T : Finset (Era V E)) (i : Mask D) :=
  total (timesOf g T i) (fun b => if 2 < weight g F b then 1 else 0)
def nonSingle (g : Net V E D) (F : Finset E) (T : Finset (Era V E)) (i : Mask D) :=
  total (timesOf g T i) (fun b => if weight g F b=1 then 0 else 1)

omit [Fintype E] [DecidableEq D] in
theorem two_parts (a : Scene g P F h Y T) (i : Mask D) :
    singleTime g F T i+nonSingle g F T i = g.publicTime P h i := by
  rw [singleTime,nonSingle,←total.add,←one_mul (g.publicTime P h i),←total.amount a.clock]
  exact total.eq fun b _ => by split <;> simp

def cushion (a : Scene g P F h Y T) (J : Finset V) (b : Occ V E) :=
  if letter g b ∈ a.pureWords J ∧ 2 < weight g F b then (1:ℚ) else 0

def excess (a : Scene g P F h Y T) (J : Finset V) :=
  total (book g T) (cushion a J)

omit [Fintype E] [DecidableEq D] in
theorem spare_high (a : Scene g P F h Y T) (J : Finset V) :
    excess a J = ∑ i ∈ a.pureWords J,more g F T i := by
  rw [excess,total.split a.clock]
  have hs : a.pureWords J ⊆ g.labels P h := filter_subset ..
  rw [←inter_eq_right.mpr hs,←filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases he : i ∈ a.pureWords J
  · rw [ite_eq_left he]
    exact total.eq fun b hb => by simp only [cushion,(mem_times.mp hb).2,he,true_and]
  rw [ite_eq_right he]
  exact sum_eq_zero fun b hb => by simp [cushion,(mem_times.mp hb).2,he]

omit [Fintype E] [DecidableEq D] in
theorem cushion_nn (a : Scene g P F h Y T) (J) (b) : 0 ≤ cushion a J b := by
  unfold cushion;split <;> norm_num
omit [Fintype E] [DecidableEq D] in
theorem excess_nn (a : Scene g P F h Y T) (J) : 0 ≤ excess a J :=
  total.nn fun _ _ => cushion_nn a _ _

def maskRequest (J : Finset V) (go : Bool) (u : Mask D) (b : Occ V E) :=
  if letter g b ∈ a.pureWords J then expectedAt (weight g F b)
    (oddVal (letter g b) (B.singleMask R J go u)) else 0
def chargeable (J : Finset V) (go : Bool) (u : Mask D) (b : Occ V E) :=
  if letter g b ∈ a.pureWords J then oddPay (weight g F b)
    (oddVal (letter g b) (B.singleMask R J go u)) else 0

omit [Fintype E] [DecidableEq D] in
theorem width_positive (a : Scene g P F h Y T) (hb : b ∈ book g T) :
    0 < weight g F b := Net.width_pos a.minimal.serves (frozen a.clock
      (at_book.mp hb).1 (at_book.mp hb).2) ((funded a.clock a.history).active _ hb)

include B R in
theorem resides (hb : b ∈ book g T) (hi : owners g P F (letter g b)={J})
    (hw : weight g F b ≤ 2) : crossings g F b ⊆ tree g P F J :=
  (B.folder R false (fun _ => false)).primary_share
      (at_book.mp hb).1 (at_book.mp hb).2 hi hw

theorem chargeable_bound (J : Finset V) (go : Bool) (u : Mask D) (hb : b ∈ book g T) :
    B.chargeable R J go u b ≤ unused g P F J (B.contracted R J go u) b ∧
    B.maskRequest R J go u b ≤ B.chargeable R J go u b+cushion a J b := by
  unfold chargeable maskRequest
  split
  next hi =>
    refine ⟨on_path a.clock a.routing hb (width_positive a hb)
      (B.resides R hb (mem_filter.mp hi).2.2) _,?_⟩
    rw [cushion,oddPay]
    by_cases h₁ : weight g F b≤2
    · simp only [hi,h₁,true_and,not_lt.mpr h₁,ite_true,ite_false,add_zero,le_refl]
    rw [ite_eq_left (And.intro hi (lt_of_not_ge h₁)),ite_eq_right h₁,zero_add]
    exact (payable (odd_range ..).1 (odd_range ..).2).2
  rw [zero_add]
  exact ⟨unused_nn ..,cushion_nn ..⟩
end Brief
end
end R67.Era.Season.Scene
