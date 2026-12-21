import Word3.BatchTask
/-! Exact sparse-to-dense loading using the same primary key order as
the correction phase. Duplicate logical field labels are allowed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
open Panel

theorem sum_keys {s : Finset ℤ} {v : ℕ → ℤ} (h : Link.Indexes s v) (f : ℤ → ℤ) :
    (∑ i : Fin s.card, f (v i.val)) = ∑ z ∈ s, f z := by
  refine Finset.sum_bij (fun i _ => v i.val) (fun i _ => h.member i.isLt) ?_ ?_
    (fun _ _ => rfl)
  · intro i _ j _ e
    exact Fin.ext (h.inj i.isLt j.isLt e)
  · intro z hz
    have t := h.mem_iff.mpr (Finset.mem_toList.mpr hz)
    obtain ⟨i,u,e⟩ := List.mem_map.mp t
    exact ⟨⟨i,List.mem_range.mp u⟩,Finset.mem_univ _,e⟩

namespace Task
variable (x : Task T w) (u : x.Chunk)

def delta := offsets T.block u.1.2.2
def column := shift x.R x.level u.2

def records : Dual x.data.left.card x.data.right.card
    (LeftKey p m k x.v x.e) (UnshiftedKey p m k x.v x.e (Binary x.j)) where
  left i := lhs (x.delta u) (x.data.x (x.a i.val))
  right i := rhs (x.delta u) u.1.1 x.level (x.data.y (x.b i.val))
  f i := if (x.data.x (x.a i.val)).1.1=u.1.1 then x.fa (x.a i.val) else 0
  g i := if sent u.1.1 u.1.2.1 x.level u.2 (x.data.y (x.b i.val)).1.1 then x.fb (x.b i.val) else 0

theorem left_eq :
    let y := x.records u
    leftOf y.rows y.weight = Post.leftBank (mass x.data.left x.data.x x.fa u.1.1) (x.delta u) := by
  intro y
  funext h a b t
  rw [Dual.left_at]
  let f := fun z => if lhs (x.delta u) (x.data.x z) = (h,a,b,t) then
    if (x.data.x z).1.1=u.1.1 then x.fa z else 0 else 0
  apply (sum_keys x.orderA f).trans
  unfold Post.leftBank mass
  apply Finset.sum_congr rfl
  intro z _
  unfold f
  generalize x.data.x z = j
  rcases j with ⟨⟨i,j⟩,l,q⟩
  simp only [lhs_iff,←ite_and,Prod.mk.injEq]
  apply if_congr _ rfl rfl
  tauto

theorem right_eq :
    let y := x.records u
    rightOf y.rows y.weight = (fun l t =>
      Post.rightBank (rightTable x.data.right x.data.y x.fb u.1.1 u.1.2.1 x.level u.2 t)
        (x.delta u) l) := by
  intro y
  funext l t b s
  rw [Dual.right_at]
  let f := fun z => if rhs (x.delta u) u.1.1 x.level (x.data.y z) = (l,t,b,s) then
    if sent u.1.1 u.1.2.1 x.level u.2 (x.data.y z).1.1 then x.fb z else 0 else 0
  apply (sum_keys x.orderB f).trans
  unfold Post.rightBank
  apply Eq.trans _ (one_right x.grid.pbig u.1.1 u.1.2.1 x.level u.2 t
    x.data.right x.data.y x.fb (-(l+Post.second (x.delta u))) b s).symm
  apply Finset.sum_congr rfl
  intro z _
  simp only [f,←ite_and]
  apply if_congr _ rfl rfl
  have h := rhs_iff (x.delta u) u.1.1 x.level (x.data.y z) l t b s
  constructor
  · rintro ⟨r,e⟩
    obtain ⟨l,a,b,c⟩ := h.mp r
    exact ⟨e,a,l,b,c⟩
  · rintro ⟨e,a,l,b,c⟩
    exact ⟨h.mpr ⟨l,a,b,c⟩,e⟩

theorem records_bound : ∀ i < x.count, ((x.records u).weight i).natAbs ≤ (x.n+2)^w := by
  apply Dual.bound
  · intro i
    dsimp only [records]
    split
    · exact x.leftSize _ (x.orderA.member i.isLt)
    · exact Nat.zero_le _
  · intro i
    dsimp only [records]
    split
    · exact x.rightSize _ (x.orderB.member i.isLt)
    · exact Nat.zero_le _

end Task
end Word3.DenseJob
