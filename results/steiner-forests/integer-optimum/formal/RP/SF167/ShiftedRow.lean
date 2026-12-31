import RP.SF167.LocalNetwork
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
variable {Q : Partition V} {S O : Finset (Finset V)} {I L : Finset (Mask D)}


def switchable (a : Scene g P F h Y T) (i : Mask D) :=
  ¬a.known i ∧ Pricing.priority g P h i=true ∧ ∃ J ∈ owners g P F i,timely g P F T a.cap J i
def shiftable :=
  (g.labels P h).filter fun i => switchable a i ∧
    Price.R * Pricing.fraction g P h i < B.s i
def shift (i : Mask D) :=
  if switchable a i then max 0 (B.s i - Price.R*Pricing.fraction g P h i) else 0
def surplus := ∑ i ∈ g.labels P h,B.shift i*g.publicTime P h i

theorem gain_eq :
    B.surplus = ∑ i ∈ B.shiftable,
      (B.reward i-Price.R*Pricing.fraction g P h i*g.publicTime P h i) := by
  rw [surplus,shiftable,sum_filter]
  apply sum_congr rfl
  intro i hi
  unfold shift reward
  by_cases he : switchable a i
  · simp only [he,true_and,ite_true]
    split
    next hh => rw [max_eq_right (sub_nonneg.mpr hh.le),sub_mul]
    next hh => rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hh)),zero_mul]
  simp [he]

def shiftName (i : Mask D) :=
  if ht : ∃ d ∈ univ.biUnion R.names,i d≠0 then ht.choose else B.firstName i
theorem access (hi : i ∈ B.shiftable) :
    B.shiftName R i ∈ univ.biUnion R.names ∧ i (B.shiftName R i) ≠ 0 := by
  obtain ⟨J,hJ,hk⟩ := (mem_filter.mp hi).2.1.2.2
  obtain ⟨d,hd,hv⟩ := (a.basis J).witness hJ hk
  have ht : ∃ d ∈ univ.biUnion R.names,i d≠0 :=
    ⟨d,mem_biUnion.mpr ⟨_,mem_univ _,R.includes _ hd⟩,hv⟩
  rw [shiftName,dite_eq_left ht]
  exact ht.choose_spec

def avoid (i : Mask D) := ∀ j ∈ B.shiftable,i (B.shiftName R j)=0
def preserved (Q : Partition V) :=
  (withinOwners a Q).filter (B.avoid R)
def fullBook (Q : Partition V) := B.preserved R Q ∪ B.shiftable

theorem separate (Q : Partition V) :
    Disjoint (B.preserved R Q) B.shiftable := by
  apply disjoint_left.mpr
  exact fun i hi hj => (mem_filter.mp hj).2.1.1 (mem_filter.mp (mem_filter.mp hi).1).2.1

theorem different (hi : i ∈ B.shiftable) (hj : j ∈ B.shiftable) (hne : i≠j) :
    i (B.shiftName R j)=0 := by
  obtain ⟨h₁,⟨_,hp,_⟩,_⟩ := mem_filter.mp hi
  obtain ⟨h₂,⟨_,hq,_⟩,_⟩ := mem_filter.mp hj
  by_contra hn
  exact hne (Net.exclusive a.history h₁ h₂ ((Pricing.preferred a.history h₁).mp hp)
    ((Pricing.preferred a.history h₂).mp hq) hn (B.access R hj).2)

theorem live_book (Q : Partition V) : B.fullBook R Q ⊆ g.labels P h :=
  union_subset ((filter_subset ..).trans (filter_subset ..)) (filter_subset ..)

theorem all_full [Nonempty V] (hg : Docket.Grouped V cfg.b Q)
    (primary : Bool) (run : Finset V → Bool) :
    (∑ i ∈ B.fullBook R Q,B.available i) ≤ ∑ J,B.offer R primary run J := by
  let N (S) := (B.preserved R Q).filter fun i => owners g P F i ⊆ S
  let Z (S : Finset (Finset V)) := B.shiftable.filter fun i => B.shiftName R i ∈ S.biUnion R.names
  apply B.grouped R primary run hg univ (fun S => N S ∪ Z S)
  · intro S _
    exact (union_subset_union (filter_subset ..) (filter_subset ..)).trans (B.live_book R Q)
  · intro S _
    rw [inter_univ]
    refine add_private (f:=B.shiftName R) (B.basic_network R ?_) ?_
    · intro i hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      exact ⟨(mem_filter.mp (mem_filter.mp h₁).1).2.1,h₂⟩
    intro j hj
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    refine ⟨hz,(B.access R hj).2,?_,fun _ hh => B.different R (mem_filter.mp hh).1 hj⟩
    exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2 j hj
  intro i hi
  rcases mem_union.mp hi with h|h
  · obtain ⟨S,hS,h₁⟩ := (mem_filter.mp (mem_filter.mp h).1).2.2
    exact mem_biUnion.mpr ⟨S,hS,mem_union_left _ (mem_filter.mpr ⟨h,h₁⟩)⟩
  obtain ⟨J,hJ,hd⟩ := mem_biUnion.mp (B.access R h).1
  obtain ⟨S,hS,hm⟩ := mem_biUnion.mp (show J ∈ Q.biUnion id by rw [hg.whole];exact hJ)
  exact mem_biUnion.mpr ⟨S,hS,mem_union_right _ (mem_filter.mpr
    ⟨h,mem_biUnion.mpr ⟨_,hm,hd⟩⟩)⟩
end Brief
end
end R67.Era.Season.Scene
