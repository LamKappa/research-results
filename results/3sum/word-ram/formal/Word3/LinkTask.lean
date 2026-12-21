import Word3.LinkScore
import Word3.RankSideReady
import Word3.RankRepresentatives

/-! Matching Rank.Deploy.Job, including its current nested plan, all
original positions and signed carry vectors. The stored high and D
coordinates are exactly those of the earlier common plan. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

def item {l : ℕ} (v : Fin l → ℤ) (i : ℕ) := ((Collision.unique v)[i]?).getD 0

theorem unique_size {l : ℕ} (v : Fin l → ℤ) :
    (Grouped.keys v).card = (Collision.unique v).length :=
  (congrArg Finset.card (primaries_keys v).symm).trans
    (List.toFinset_card_of_nodup (Collision.nodup _))

theorem item_get {l : ℕ} (v : Fin l → ℤ) (i : ℕ) (h : i < (Collision.unique v).length) :
    item v i = (Collision.unique v).get ⟨i,h⟩ := by
  rw [item,List.getElem?_eq_getElem h];rfl

theorem item_index {l : ℕ} (v : Fin l → ℤ) : Indexes (Grouped.keys v) (item v) := by
  apply index_of_inj
  · intro i hi
    rw [unique_size] at hi
    rw [item_get _ _ hi]
    exact Collision.unique_mem.mp (List.get_mem _ _)
  · intro i hi j hj e
    rw [unique_size] at hi hj
    rw [item_get _ _ hi,item_get _ _ hj] at e
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp (Collision.nodup v) e)

theorem tail_cons {d a l v : ℕ} (P : Rank.Plan p d a (l+v)) (r : Rank.Row p d) :
    Rank.tailMap l (v+1) (P.lowStep r) = Rank.Plan.prepend (Rank.tailMap l v P) r := by
  apply LinearMap.ext
  intro x
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change (Fin.cons (r x) (P.low x) : Rank.Dig p (l+v+1))
      (Fin.succ (⟨i.val,by omega⟩ : Fin (l+v))) = _
    rw [Fin.cons_succ]
    rfl

structure Task (p m W : ℕ) [Fact p.Prime] where
  J : Job p rankOrder
  F : ℕ
  v : ℕ
  j : ℕ
  valid : J.Valid
  size : J.size = J.blocks * bitsPer p m J.blocks
  height : J.H ≤ J.tmp
  menu : j < J.H
  blocks : J.blocks ≤ W*Ram.bits J.n
  tail : v ≤ tailRows p m J.blocks
  memory : J.tmp ≤ (J.n+2)^W

namespace Task
variable (x : Task p m W)
abbrev a := x.J.blocks
abbrev h := highRows p m x.a
abbrev l := lowRows p m x.a
abbrev Z (b : Orbit.Fixed p (25*m)) :=
  history b (candidate b x.a) x.J.D (split p m x.a) rankOrder x.v
abbrev sel := Rank.FieldRam.atRow p x.J.dim (2*rankOrder) x.j
abbrev row := Rank.menu p x.J.dim (2*rankOrder) x.sel
abbrev old := x.J.D.middle rankOrder x.h x.l

abbrev length (next : Bool) := if next then x.v+1 else x.v

def result (b : Orbit.Fixed p (25*m)) (next : Bool) :
    Rank.Dig p x.J.dim →ₗ[ZMod p] Rank.Dig p (x.length next) :=
  match next with
  | false => step b x.a x.J.D x.v
  | true => trialMap b (candidate b x.a) x.J.D (split p m x.a) rankOrder x.v x.sel

def table (b : Orbit.Fixed p (25*m)) (next : Bool) : Panel ℤ b :=
  ⟨directRows p m x.a,x.a,x.length next,
    projected x.J.D (Axes.base p m x.a x.J.D) (x.result b next),
    candidate b x.a,item x.J.x.A,item x.J.x.B,item x.J.x.C,
    item_index _,item_index _,item_index _⟩

theorem high_eq : (x.Z b).1.high=x.old.high :=
  same_high b (candidate b x.a) x.J.D (split p m x.a) rankOrder x.v

theorem band_eq : Rank.middleMap x.l x.v (x.Z b).1 = x.old.low :=
  (x.J.D.finish_nested (startEvents b (candidate b x.a) x.J.D (split p m x.a) rankOrder)
    rankOrder x.h x.l x.v).2.1

theorem tail_eq : Rank.tailMap x.l x.v (x.Z b).1 = step b x.a x.J.D x.v := by
  let R := candidate b x.a
  let E := split p m x.a
  have e (i : ℕ) : Rank.tailMap x.l i (history b R x.J.D E rankOrder i).1 =
      Probe.tailMap b R x.J.D E rankOrder i := by
    induction i with
    | zero =>
      apply LinearMap.ext
      intro _
      exact Subsingleton.elim _ _
    | succ i ih =>
      let r := chosenRow b R x.J.D E rankOrder i
      exact (tail_cons (l:=x.l) (v:=i) (history b R x.J.D E rankOrder i).1 r).trans
        (congrArg (fun v => Rank.Plan.prepend v r) ih)
  exact e x.v

end Task
end Word3.Probe.Link.Launch
