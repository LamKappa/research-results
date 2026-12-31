import BOne.Lane

/-! Code can recover each primary occurrence and each scalar field
without a value-keyed address or a fresh search. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 630000
namespace BOne.Window
open Word3 Word3.Ram Word3.Rank.Deploy
open BOne.Size (order)
variable {κ p m k w U cut : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}
namespace Side
open Board
local notation "C" => Board.ctx T w U cut
variable (s : Side)
theorem length_fast : NatFast C (fun b => s.count b.r) := by
  apply Board.read (C).self (NatFast.const _ s.ctr)
    (fun i => ⟨(s.before i.r).1,(s.before i.r).2.1⟩) (fun b _ h => (s.present b.r h).1)
  simpa using (sublinear (T:=T) (w:=w) (U:=U) (cut:=cut) (fun b => s.count_le b.r))

theorem src_fast : NatFast C (fun b => s.src b.r.n) := by
  cases s
  · exact NatFast.const _ _
  · exact (NatFast.const _ _).add Board.length
  · exact (NatFast.const _ _).add ((NatFast.const _ _).mul Board.length)

variable {X : Type} {E : Context X} {π : X → Board T w U cut}
  (e : Embeds E (Board.ctx T w U cut) π) {i : (x : X) → Fin (s.count (π x).r)}
  (hi : NatFast E (fun x => (i x).val))

include e in
theorem bounded (f : X → ℕ) (h : ∀ x, f x ≤ (π x).r.n) : Bound E.n f := by
  refine ⟨1,fun x => ?_⟩
  rw [pow_one,e.n]
  exact (h x).trans (Nat.le_add_right ..)

include e hi
theorem primary : NatFast E (fun x => (s.ix (π x).r (i x)).val) := by
  apply Board.read e ((e.nat s.src_fast).add hi)
  · intro x
    have v := s.before (π x).r
    have b := (π x).r.earlier
    have u := (i x).isLt
    exact ⟨v.2.2.1.trans (Nat.le_add_right ..),by omega⟩
  · intro x y hy
    exact (s.present _ hy).2 (i x)
  · simp only [Int.natAbs_natCast]
    exact bounded e _ fun x =>
      (s.ix (π x).r (i x)).isLt.le.trans (s.cap _)

theorem ordinal : NatFast E (fun x => (s.position (π x).r (i x)).val) := by
  have r := s.primary e hi
  cases s
  · exact r
  · exact (e.nat countA).add r
  · exact ((e.nat countA).add (e.nat countB)).add r

theorem weight : Ram.Fast E (fun x => s.massAt (π x).r (s.row (π x).r (i x))) := by
  have r := s.primary e hi
  have h : Bound E.n (fun x => (s.massAt (π x).r (s.row (π x).r (i x))).natAbs) :=
    ⟨U,fun x => by rw [e.n];exact s.weight_bound _ _⟩
  cases s with
  | dst => exact Ram.Fast.const E 1
  | lhs =>
    apply Board.read e ((e.nat sourceAt).add r) _ (fun _ _ hy => hy.left _) h
    intro x
    have a : (lhs.ix (π x).r (i x)).val < (π x).r.inst.a := (lhs.ix _ _).isLt
    have b := (π x).r.endAt
    have g := (π x).r.before
    have t := (order_of (π x).r.j).2.2.2.2.2
    change (π x).r.j.tmp ≤ (π x).r.src at g
    change (π x).r.src+(π x).r.inst.a+(π x).r.inst.b ≤ (π x).r.start at b
    constructor <;> omega
  | rhs =>
    apply Board.read e (((e.nat sourceAt).add (e.nat countA)).add r) _
      (fun _ _ hy => hy.right _) h
    intro x
    have a : (rhs.ix (π x).r (i x)).val < (π x).r.inst.b := (rhs.ix _ _).isLt
    have b := (π x).r.endAt
    have g := (π x).r.before
    have t := (order_of (π x).r.j).2.2.2.2.2
    change (π x).r.j.tmp ≤ (π x).r.src at g
    change (π x).r.src+(π x).r.inst.a+(π x).r.inst.b ≤ (π x).r.start at b
    constructor <;> omega

end Side
end BOne.Window
