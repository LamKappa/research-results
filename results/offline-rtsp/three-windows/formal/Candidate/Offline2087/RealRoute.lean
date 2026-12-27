import Candidate.Offline2087.Fasten
namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {b : Region C V} {g : Routes C V} {q : Post C V} {u : List Nat}
    {i j : C} {x y : V} {e : Edge V} {B K M N : Nat}

variable (b)
def raw (w : Paint C V) (i : C) :=
  sumOn b.f.labels (fun j => if rank b.f i≤rank b.f j then sumOn (w j) (fare b.f.d) else 0)

def More (w : Paint C V) :=
  (∀ i, Packed (b.marks i) (w i)) ∧ (∀ i, b.live i=false → w i=[]) ∧
    ∀ x, b.area x=true → ∃ i, rank b.f (b.first x)≤rank b.f i ∧
      x∈Island.offered b.marks w i

variable {b} {w : Paint C V}
namespace Given
variable (h : b.Given g N M B)
include h

theorem more (m : b.More w) : b.GoodMore (mapRide b.project w) := by
  refine ⟨fun i => map_packed h.grid.pts h.grid.nd (fun _ u => h.setup.projected u) (m.1 i),
    ?_,?_,?_⟩
  · intro i a;rw [mapRide,mapGraph,m.2.1 i a,List.map_nil]
  · intro i e u
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp u
    exact ⟨h.setup.in_place _,h.setup.in_place _⟩
  · intro x a
    obtain ⟨_,_,_,n,_⟩ := h.start a
    obtain ⟨i,u,z⟩ := m.2.2 _ a
    have k : b.project x=x := ite_eq_left a
    refine ⟨i,Nat.le_trans n u,?_⟩
    rcases List.mem_append.mp z with p|p
    · exact List.mem_append_left _ (k ▸ h.setup.projected p)
    · have t := projected_hit b.project p;rw [k] at t
      exact List.mem_append_right _ t

theorem payment (w : Paint C V) (i : C) :
    suffix b.f (b.finish (target b.f g) w) i ≤
      b.raw w i+(b.f.labels.length:Rat)*(2*b.P) := by
  let z := b.attach (target b.f g)
  have p₀ : paint (b.finish (target b.f g) w)=Paint.append z w :=
    paint_combine h.grid.toRegular _
  rw [←suffix_eq h.grid.toRegular,raw,←sumOn_constant,←sumOn_add]
  apply sumOn_mono
  intro j _
  have paid : sumOn (z j) (fare b.f.d)≤2*b.P := (h.padded j).2.1
  have n := b.posP
  rw [price,p₀,Paint.append,sum_append]
  split <;> grind

theorem simulate {w : Paint C V} (v : b.More w)
    (γ : Rat) (cap : ∀ i, b.raw (mapRide b.project w) i+(b.f.labels.length:Rat)*(2*b.P) ≤
      γ*Blocks.total b.f g-spentBefore b.f g i) :
    let t := b.finish (target b.f g) (mapRide b.project w)
    Fits b.f b.area b.p g t ∧ Attains b.f g t γ :=
  ⟨h.fits (h.more v),fun i => Rat.le_trans (h.payment _ i) (cap i)⟩

end Given

theorem actual_bill (b : Region C V) (u : List Nat) (w : Paint C V) (i : C) :
    Paint.bill (b.town u).axis (b.town u).d w i =
    b.raw (mapRide b.project w) i*b.scale u := by
  rw [raw,←sum_scale]
  change sumOn b.f.labels (fun j => if rank b.f i≤rank b.f j then
    sumOn (w j) (fare (b.normalized u)) else 0)=_
  apply sumOn_congr;intro j _
  split
  · exact cost_map _ _ _ _
  · exact (Rat.zero_mul _).symm

theorem direct_more {Z : Rat} (m : (b.town u).Complete w Z) : b.More w :=
  ⟨m.good.localRoot,m.good.active,fun x _ => by
    obtain ⟨i,_,p,q⟩ := m.served x
    exact ⟨i,p,q⟩⟩

end Offline2087.Blocks.Region
