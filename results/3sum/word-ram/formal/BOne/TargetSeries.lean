import BOne.CellPitch

/-! Recover the requested position, the complementary high row, and
the target colour from the original occurrence arrays. The layer match
is a finite search independent of the signed sum. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 12288
namespace BOne.Window
open Word3 Word3.Ram Word3.Rank.Packed
variable {κ p m k w U cut : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}

namespace Board
variable {X : Type} {E : Context X} {π : X → Board T w U cut}
  (e : Embeds E (ctx T w U cut) π)
  {i : (x : X) → Fin (π x).r.inst.c} (hi : NatFast E (fun x => (i x).val))

include e hi
theorem target :
    let a := fun x => (π x).r.targetKey (i x)
    Series E (N:=fun x => (π x).r.a) (fun x => (a x).1) ∧
    Series E (N:=fun x => (π x).r.b) (fun x => (a x).2) ∧
    NatFast E (fun x => (π x).r.targetInk (i x)) := by
  intro a
  let u := fun x => (π x).r.targetPos (i x)
  have h : NatFast E (fun x => (u x).val) :=
    ((e.nat countA).add (e.nat countB)).add hi
  have b := e.nat labelsAt
  have c := e.nat total
  obtain ⟨ha,hb,ht⟩ := sizes (T:=T) (w:=w) (cut:=cut) (U:=U)
  refine ⟨?_,?_,?_⟩
  · apply vector e (ha.pull e) (b.add h)
    · intro x
      simpa only [zero_mul,add_zero] using (π x).r.cell_room (u x) 0 (by decide)
    · exact fun x _ hy => ((π x).r.target_code hy (i x)).1
  · apply vector e (hb.pull e) ((b.add c).add h)
    · intro x
      simpa only [one_mul] using (π x).r.cell_room (u x) 1 (by decide)
    · exact fun x _ hy => ((π x).r.target_code hy (i x)).2.1
  · apply read e ((b.add ((NatFast.const _ 2).mul c)).add h)
    · exact fun x => (π x).r.cell_room (u x) 2 le_rfl
    · exact fun x _ hy => ((π x).r.target_code hy (i x)).2.2
    · simp only [Int.natAbs_natCast]
      exact ((ht.pull e).short.pow p).of_le fun _ => (pack_lt _).le

theorem expanded_target :
    let z := fun x => (π x).r.loc .dst ((π x).r.inst.C (i x))
    Series E (N:=fun x => (π x).r.depth) (fun x => (z x).1) ∧
      Series E (N:=fun x => (π x).r.depth) (fun x => (z x).2) := by
  obtain ⟨a,b,_⟩ := target e hi
  exact full_words e (fun x => (π x).r.targetKey (i x)) a b

theorem swapped {v : (x : X) → Rank.Dig p (π x).r.a}
    (hv : Series E v) : Series E (N:=fun x => (π x).r.depth)
      (fun x => (π x).r.query ((π x).r.inst.C (i x)) (v x)) := by
  have hs := (repeatCount (T:=T) (w:=w) (U:=U) (cut:=cut)).pull e
  have ha := (sizes (T:=T) (w:=w) (U:=U) (cut:=cut)).1.pull e
  have left : Series E (N:=fun x => (π x).r.depth)
      (fun x => (π x).r.maps.hi (v x)) :=
    split_series (d:=Seven.highBits*m) hs.read
      (zero_extend (fun x => (π x).r.high) ha.read hv)
  exact (expanded_target e hi).1.zip left (·-·)

end Board

theorem fast_choice {X : Type} {E : Context X} {f : X → ℕ → ℕ} {a : X → ℕ}
    (n : ℕ) (h : ∀ i, NatFast E (fun x => f x i)) (ha : NatFast E a) :
    NatFast E (fun x => choose n (f x) (a x)) := by
  unfold choose
  generalize List.range n = l
  induction l with
  | nil => exact NatFast.const _ _
  | cons i l ih =>
    apply (NatFast.ite ((h i).eq ha) (NatFast.const _ i) ih).change
    intro x
    by_cases t : f x i = a x <;> simp [t]

namespace Board
variable {X : Type} {E : Context X} {π : X → Board T w U cut}
  (e : Embeds E (Grid T w U cut) π)
  {i : (x : X) → Fin (π x).r.inst.c} (hi : NatFast E (fun x => (i x).val))

include e hi
theorem destination :
    NatFast E (fun x => (π x).r.dest ((π x).r.inst.C (i x))) := by
  have h := (back (T:=T) (w:=w) (U:=U) (cut:=cut) 3).chain e
  obtain ⟨a,b,t⟩ := target h hi
  have u := address_words h (fun x => (π x).r.targetKey (i x)) a b
  exact fast_choice _ (fun i => (bank_at e .dst i _ u).1) t

end Board
end BOne.Window
