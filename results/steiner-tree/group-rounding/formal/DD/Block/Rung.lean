import DD.Block.Branch
namespace DD.Block
open KSum Finset Clock Twig Early Budget
noncomputable section
variable {V ι : Type} [DecidableEq V]

/-- A regular position. The physical arc is the left leaf and the
whole right branch is the next position, with its original stem. -/
structure Rung (A : World V ι) (X Y : Branch V) : Prop where
  tree : ∃ v, X.t = .fork v (.tip X.v) X.x Y.t Y.w
  good : A.Region X.t
  below : A.Region Y.t
  gain : 0 < X.w
  short : X.w ≤ X.x
  leaf : |X.x-2*X.w| ≤ X.w/50
  turn : |Y.length-3*X.w| ≤ X.w/50
  length : |Y.r-X.w| ≤ X.w/50
  next : 99/100*X.w ≤ Y.w ∧ Y.w ≤ 101/100*X.w
  scale : Y.length ≤ 101/100*X.length

namespace Rung
variable {X Y Z : Branch V} {A : World V ι} (q : Rung A X Y)
include q
theorem w0 : 0 ≤ X.w := q.gain.le
theorem x0 : 0 ≤ X.x := q.w0.trans q.short
theorem child : 0 ≤ Y.w := (mul_nonneg (by norm_num) q.w0).trans q.next.1
theorem long : 0 ≤ X.length := add_nonneg q.w0 q.x0
theorem trig : trigger X.t = Y.v := by
  obtain ⟨v,h⟩ := q.tree
  rw [h];rfl

theorem size : X.cost = Y.cost+X.length := by
  have u : X.t.cost = 0+X.x+Y.t.cost+Y.w := by
    obtain ⟨v,h⟩ := q.tree
    rw [h];rfl
  rw [Branch.cost,u,Branch.cost,Branch.length];ring

theorem carry_eq : X.r = X.x-X.w := by
  exact max_eq_right (sub_nonneg.mpr q.short)

theorem signal_eq (S : Finset V) :
    let k := if Y.v ∉ S then min X.x (Y.carry S) else X.x
    X.carry S = remain k X.w ∧
    X.charge S = (if X.v ∈ S then X.x else 0)+Y.charge S + spend (X.v ∉ S) X.w k := by
  obtain ⟨v,h⟩ := q.tree
  have yr : 0 ≤ Y.carry S ∧ Y.carry S ≤ Y.r :=
    carry_range S q.below.sorted q.below.legal q.child
  have conv : cap X.x 0 Y.r 0 Y.x = min X.x Y.r := by
    have g : Y.r ≤ max (max 0 Y.r) (min 0 Y.x) :=
      (le_max_right ..).trans (le_max_left ..)
    rw [cap,zero_add,min_eq_left g]
  have price : min (cap X.x 0 Y.r 0 Y.x) (0+Y.carry S) = min X.x (Y.carry S) := by
    rw [conv,zero_add,min_assoc,min_eq_right yr.2]
  have x : slack (.tip X.v) X.x = 0 := by
    simp [slack,BTree.near,remain,neg_nonpos.mpr q.x0]
  have p : quote S X.t X.w = quote S (.fork v (.tip X.v) X.x Y.t Y.w) X.w := by rw [h]
  intro k
  rw [Branch.carry,Branch.charge,p,quote,quote]
  simp only [x,BTree.rep,BTree.near,add_zero]
  have l : signal (Y.v ∉ S) X.x 0 Y.r 0 Y.x 0 (Y.carry S) = k := by rw [signal,price]
  change remain (signal (Y.v ∉ S) X.x 0 Y.r 0 Y.x 0 (Y.carry S)) X.w = _ ∧
    (if X.v ∈ S then X.x else 0)+Y.charge S+
      spend (X.v ∉ S) X.w (signal (Y.v ∉ S) X.x 0 Y.r 0 Y.x 0 (Y.carry S)) = _
  rw [l]
  exact ⟨rfl,rfl⟩

theorem falls : heightAfter X.t X.w ≤ max 0 (Y.r-X.w) := by
  obtain ⟨v,h⟩ := q.tree
  have x : slack (.tip X.v) X.x = 0 := by
    simp [slack,BTree.near,remain,neg_nonpos.mpr q.x0]
  have ky : cap X.x (slack (.tip X.v) X.x) Y.r 0 Y.x ≤ Y.r := by
    rw [x]
    exact (min_le_right ..).trans ((min_le_left ..).trans_eq (zero_add _))
  have e : heightAfter X.t X.w =
      max 0 (cap X.x (slack (.tip X.v) X.x) Y.r 0 Y.x - min X.w X.x) := by
    rw [h,heightAfter,Site.U,Site.k,Site.z]
    simp only [Site.left,BTree.near,add_zero]
    rfl
  rw [e,min_eq_left q.short]
  exact max_le_max le_rfl (sub_le_sub_right ky _)

theorem port_eq (R : ℝ) (S : Finset V) : X.port R S =
    (((Twig.table R S (.tip X.v)).edge X.x).join (Y.port R S)).edge X.w := by
  have p : ∃ v, Twig.table R S X.t =
      Twig.table R S (.fork v (.tip X.v) X.x Y.t Y.w) := by
    obtain ⟨v,h⟩ := q.tree;exact ⟨v,congrArg (Twig.table R S) h⟩
  obtain ⟨v,h⟩ := p
  rw [Branch.port,h,Twig.table];rfl
end Rung
end
end DD.Block
