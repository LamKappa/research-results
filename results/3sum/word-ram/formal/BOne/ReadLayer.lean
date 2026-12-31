import BOne.BatchSlots

/-! Random access to the requested high row of any finished layer.
The index may depend on the input, and canonical and noncanonical
original positions are both allowed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8900
set_option synthInstance.maxSize 12400
namespace BOne.Window
open Word3 Word3.Ram Finset
variable {X : Type} {C : Context X}

theorem fixed_sum {A : Type} (s : Finset A) (f : X → A → ℤ)
    (h : ∀ i ∈ s, Ram.Fast C (fun x => f x i)) :
    Ram.Fast C (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Ram.Fast.const C 0
  | @insert a s ha ih =>
    apply ((h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))).change
    intro x
    rw [sum_insert ha]

theorem take_one {n : ℕ} {i : X → ℕ} (hi : NatFast C i) (h : ∀ x, i x < n)
    (f : X → ℕ → ℤ) (ok : ∀ j < n, Ram.Fast C (fun x => f x j)) :
    Ram.Fast C (fun x => f x (i x)) := by
  let v := fun x j => if i x = j then f x j else 0
  have r : ∀ j ∈ range n, Ram.Fast C (fun x => v x j) := by
    intro j hj
    exact Ram.Fast.ite (hi.eq (NatFast.const _ j)) (ok j (mem_range.mp hj)) (Ram.Fast.const _ 0)
  apply (fixed_sum (range n) v r).change
  intro x
  simp [v,h x]

namespace Board
variable {κ p m k w U cut : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}
local notation "V" => Board T w U cut
variable {π : X → Board T w U cut} (e : Embeds C (packed T w U cut) π)
  (large : minimum p ≤ cut)

def key (b : V) (i : Fin b.r.rows) := b.r.inst.C (b.r.goal i)
def site (b : V) (i : Fin b.r.rows) := b.r.loc .dst (b.key i)
def column (b : V) (i : Fin b.r.rows) := b.r.query (b.key i) (b.r.inner i)
def offset (b : V) (i : Fin b.r.rows) :=
  Emitter.numbering p m b.r.depth (Emitter.pack (b.site i) (b.column i))

include e
theorem from_board : Embeds C (ctx T w U cut) π :=
  (back 3).chain (prior.chain e)

variable {i : (x : X) → Fin (π x).r.rows} (hi : NatFast C (fun x => (i x).val))
include hi

theorem read_offset : NatFast C (fun x => ((π x).offset (i x)).val) := by
  have f := from_board e
  obtain ⟨h,j⟩ := indices f hi
  obtain ⟨a,b⟩ := expanded_target f h
  have q := swapped f h j
  exact Emitter.encode (z:=fun x => (π x).site (i x)) (y:=fun x => (π x).column (i x))
    (repeatCount.pull f) a b q

include large
theorem read_layer (t : Triple p) :
    Ram.Fast C (fun x => (data t (π x)).raw ((π x).site (i x)) ((π x).column (i x))) := by
  have addr := ((from_board e).nat (port_fast t)).add (read_offset e hi)
  apply Ram.Fast.load addr
  · intro x D m h
    obtain ⟨ok,u⟩ := e.ready h
    have f := ((π x).fits_all large).trans ok.enter.space
    have g := (π x).port_le t
    refine ⟨(Nat.add_lt_add_left ((π x).offset (i x)).isLt _).trans_le
      (g.trans ((Nat.le_add_right ..).trans f)),?_⟩
    exact (u t (mem_univ _) _).trans (Emitter.exact _ _ _)
  · exact ⟨1+(U+1+(U+1)),fun x => by
      rw [e.n]
      exact (π x).r.raw_bound _ _ _ _ _⟩

def entry (b : V) (i : Fin b.r.rows) :=
  b.r.evaluate (fun D z y => D.raw z y) (b.key i) (b.r.inner i)

theorem entry_fast : Ram.Fast C (fun x => (π x).entry (i x)) := by
  have f := from_board e
  have a := destination (prior.chain e) (indices f hi).1
  have h (x : X) : (π x).r.dest ((π x).key (i x)) < Depth p :=
    ((π x).r.dest_eq _ (Grouped.key_mem _ ((π x).r.goal (i x)))).1
  unfold entry Page.evaluate
  apply fixed_sum
  intro j hj
  apply fixed_sum
  intro l hl
  exact take_one a h (fun x t =>
    ((π x).r.layer j l t).raw ((π x).site (i x)) ((π x).column (i x)))
    fun t ht => read_layer e large hi (⟨j,mem_range.mp hj⟩,⟨l,mem_range.mp hl⟩,⟨t,ht⟩)

end Board
end BOne.Window
