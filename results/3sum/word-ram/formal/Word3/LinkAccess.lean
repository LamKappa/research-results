import Word3.LinkColumns

/-! Bridge from the deployed arrays to the uniform source interface
of the full RAM trial. The reader takes a compact ordinal, loads its
stored position and then the corresponding raw projection words. -/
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

section
variable {r : ℕ} (S : (x : Task p m W) → Side b x r)

theorem count_fast :
    NatFast (ctx b W) (fun x => (Grouped.keys (S x).val).card) := by
  apply fixed (ctx b W).self (r+1)
  · intro x
    have := (S x).reg
    exact .inl (by omega)
  · intro x y h
    rw [unique_size,Collision.unique,List.length_map]
    exact ((S x).readings y h).2.1
  · intro x
    have := x.areas
    exact (S x).length.trans (by change x.J.n ≤ x.J.tmp;omega)

theorem start_fast :
    NatFast (ctx b W) (fun x => (S x).start) :=
  fixed (ctx b W).self r
    (fun x => .inl (by have := (S x).reg;omega))
    (fun x y h => ((S x).readings y h).1)
    (fun x => (Nat.le_add_right _ _).trans (S x).high)

theorem position_fast (e : Embeds E (ctx b W) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (S (π y)).val).card) :
    NatFast E (fun y => (S (π y)).position (j y)) := by
  apply fetch e ((e.nat (start_fast S)).add hj)
  · intro y
    have := (π y).areas
    have := (S (π y)).low
    have := (S (π y)).high
    have := (hi y).trans_le (S (π y)).length
    unfold Job.static;omega
  · exact fun y _ h => (S (π y)).stored (hi y) h
  · exact (e.nat (stride b W)).word.of_le fun y => ((S (π y)).position_ok (hi y)).1.le

theorem side_reads (next : Bool) : Reads (ctx b W) (p:=p) (k:=25*m)
    (a:=fun x => x.a) (d:=fun x => directRows p m x.a) (v:=fun x => x.length next)
    (fun x => (Grouped.keys (S x).val).card)
    (fun x j => fields b x next ((S x).label (item (S x).val j))) := by
  refine ⟨count_fast S,?_⟩
  intro Y E π e j hj h
  let pos := fun y => (S (π y)).pos (h y)
  have f := read_fields e (pos:=pos) (position_fast S e j hj h) next
  have g : (fun y => fields b (π y) next ((π y).J.all (pos y))) =
      (fun y => fields b (π y) next ((S (π y)).label (item (S (π y)).val (j y)))) :=
    funext fun y => congrArg (fields b (π y) next) ((S (π y)).value (h y))
  rw [g] at f
  exact f

end

theorem source (b : Orbit.Fixed p (25*m)) (W : ℕ) (next : Bool) :
    Source (ctx b W) (fun x => x.table b next) :=
  ⟨(width b W).directRows, width b W, depth b W next, shifts b W,
    side_reads (A b) next, side_reads (B b) next, side_reads (C b) next⟩

end Task
end Word3.Probe.Link.Launch
