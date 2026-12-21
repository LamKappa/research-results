import Word3.LinkLabels

/-! Physical order of the first positions. The selected original
position identifies a carry vector and all the projection fields. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Task
variable {x : Task p m W} {D : Device} {y : Store} {q i : ℕ}
variable {Y : Type} {E : Context Y} {π : Y → Task p m W} {a f : Y → ℕ}

structure Side (b : Orbit.Fixed p (25*m)) (x : Task p m W) (r : ℕ) where
  l : ℕ
  val : Fin l → ℤ
  start : ℕ
  offset : ℕ
  label : ℤ → Rank.Dig p x.J.dim
  count : l ≤ x.J.n
  range : offset + l ≤ x.J.total
  low : x.J.positions ≤ start
  high : start+x.J.n ≤ x.J.tmp
  reg : 26 ≤ r ∧ r ≤ 32
  readings : ∀ y, Permanent b x y →
    y r = start ∧ y (r+1) = (Collision.primaries val).length ∧
    Rank.Partition.data y start (Collision.unique val) (Rank.Deploy.moved offset val)
  actual : ∀ i : Fin l,
    x.J.all ⟨offset+i.val,by change offset+i.val < x.J.total;omega⟩ = label (val i)

namespace Side
variable {r : ℕ} (s : Side b x r)

def position (j : ℕ) := s.offset + primaryIndex s.val (item s.val j)

theorem length : (Grouped.keys s.val).card ≤ x.J.n := by
  rw [unique_size,Collision.unique,List.length_map]
  exact (primaries_length _).trans s.count

theorem position_ok {j : ℕ} (h : j < (Grouped.keys s.val).card) :
    s.position j < x.J.total ∧
    ∃ i : Fin s.l, s.position j=s.offset+i.val ∧ s.val i=item s.val j := by
  obtain ⟨i,hi,he⟩ := index_exists (v:=s.val) (Collision.unique_mem.mpr ((item_index s.val).member h))
  rw [position,he]
  exact ⟨by have := s.range;omega,i,rfl,hi⟩

def pos {j : ℕ} (h : j < (Grouped.keys s.val).card) : Fin x.J.total :=
  ⟨s.position j,(s.position_ok h).1⟩

theorem value {j : ℕ} (h : j < (Grouped.keys s.val).card) :
    x.J.all (s.pos h) = s.label (item s.val j) := by
  obtain ⟨i,he,hi⟩ := (s.position_ok h).2
  have hpos : s.pos h = ⟨s.offset+i.val,by have := s.range;omega⟩ := Fin.ext he
  rw [hpos,s.actual,hi]

theorem stored {j : ℕ} (h : j < (Grouped.keys s.val).card) (hy : Permanent b x y) :
    y (s.start+j)=s.position j := by
  have hj := h.trans_eq (unique_size s.val)
  have he := (s.readings y hy).2.2 ⟨j,hj⟩
  rw [position,item_get _ _ hj]
  exact he

end Side

end Task
end Word3.Probe.Link.Launch
