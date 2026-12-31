import BOne.PageCode

/-! Every scalar source is read from the local physical input or built
by charged arithmetic. The length of a front score prefix need not
coincide with the number of positional rows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8192
namespace BOne.Window
open Word3 Word3.Ram Word3.Rank.Deploy
open BOne.Size (order)
variable {κ p m k w U cut : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}

namespace Page
variable (r : Page T w U)
theorem in_header {i : ℕ} (hi : i ≤ 34) :
    22 ≤ header order+i ∧ header order+i < r.start := by
  have h := r.control
  unfold gate at h
  have h0 := (order_of r.j).1
  omega
theorem earlier : r.j.O+4*r.j.total ≤ r.start :=
  r.j.matrix_layout.symm.le.trans ((order_of r.j).2.2.2.2.1.trans r.top)
theorem time_ge : r.area ≤ r.time :=
  Nat.pow_le_pow_right (Nat.zero_lt_of_lt r.x.positive) (by decide)
end Page

namespace Board
local notation "W" => Board T w U cut
local notation "C" => ctx T w U cut
variable {X : Type} {E : Context X} {π : X → Board T w U cut}
theorem start_word (h : Embeds E C π) :
    NatFast E (fun x => (π x).K) :=
  h.nat (NatFast.reg C 0 (by decide : 0 < 1) (fun r => r.sizeWord)
    ⟨1,fun b => by
      rw [pow_one];exact b.hi.trans (Nat.le_add_right ..)⟩)

theorem read {f : X → ℤ} {i : X → ℕ} (h : Embeds E C π)
    (hi : NatFast E i) (low : ∀ x, 22 ≤ i x ∧ i x < (π x).r.start)
    (val : ∀ x y, (π x).r.Stored y → y (i x) = f x)
    (bound : Bound E.n fun x => (f x).natAbs) : Ram.Fast E f := by
  apply Ram.Fast.port (hi.sub (NatFast.const _ 9)) _ bound
  intro x D z g
  have b : Ready (π x) D z := h.ready g
  obtain ⟨y,hy,hd⟩ := b.source
  have l := low x
  rw [hd,b.len,Port.line_word l.1,val x y hy]
  exact ⟨by omega,rfl⟩

theorem fixed {i : ℕ} {f : W → ℕ} (hi : i ≤ 34)
    (v : ∀ b y, b.r.Stored y → y (header order+i) = (f b:ℤ))
    (hw : Bound (C).n f) : NatFast C f := by
  apply read (C).self (NatFast.const C (header order+i)) (fun b => b.r.in_header hi) v
  simpa using hw

theorem sublinear {f : W → ℕ} (h : ∀ b, f b ≤ b.r.n) : Bound (C).n f :=
  ⟨1,fun x => by rw [pow_one];exact (h x).trans (Nat.le_add_right ..)⟩

theorem length : NatFast C (fun b => b.r.n) :=
  fixed (i:=15) (by decide) (fun _ _ h => h.saved.n) (sublinear fun _ => le_rfl)
theorem countA : NatFast C (fun b => b.r.inst.a) :=
  fixed (i:=16) (by decide) (fun _ _ h => h.saved.a)
    (sublinear fun b => b.r.x.ready.admissible.lengthA)
theorem countB : NatFast C (fun b => b.r.inst.b) :=
  fixed (i:=17) (by decide) (fun _ _ h => h.saved.b)
    (sublinear fun b => b.r.x.ready.admissible.lengthB)
theorem countC : NatFast C (fun b => b.r.inst.c) :=
  fixed (i:=18) (by decide) (fun _ _ h => h.saved.c)
    (sublinear fun b => b.r.x.ready.admissible.lengthC)

theorem startAt : NatFast C (fun b => b.r.start) :=
  fixed (i:=34) (by decide) (fun _ _ h => h.place) ⟨4,fun b => b.r.bound⟩
theorem sourceAt : NatFast C (fun b => b.r.src) :=
  fixed (i:=33) (by decide) (fun _ _ h => h.weights)
    ((startAt (T:=T) (w:=w) (U:=U) (cut:=cut)).word.of_le fun b =>
      (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans b.r.endAt))
theorem labelsAt : NatFast C (fun b => b.r.j.O) :=
  fixed (i:=23) (by decide) (fun _ _ h => h.saved.base)
    ((startAt (T:=T) (w:=w) (U:=U) (cut:=cut)).word.of_le fun b => (Nat.le_add_right ..).trans b.r.earlier)
theorem total : NatFast C (fun b => b.r.j.total) := (countA.add countB).add countC

theorem repeatCount : Width C (fun b => b.r.depth) := by
  have he : LogCount (C).n (fun b => b.r.depth) :=
    ⟨1,fun b => (b.r.x.shortBlocks.trans_eq (one_mul _).symm)⟩
  exact ⟨fixed (i:=19) (by decide) (fun _ _ h => h.given.2) he.tiny.bound,he⟩

theorem sizes :
    Width C (fun b => b.r.a) ∧ Width C (fun b => b.r.b) ∧ Width C (fun b => b.r.c) := by
  have h : LogCount (C).n (fun b => b.r.a) :=
    ((repeatCount (T:=T) (w:=w) (U:=U) (cut:=cut)).short.left (Seven.highBits*m)).of_le fun b => b.r.high
  have l : LogCount (C).n (fun b => b.r.b) :=
    ((repeatCount (T:=T) (w:=w) (U:=U) (cut:=cut)).short.left (Seven.siteBits*m)).of_le fun b => b.r.middle
  have t : LogCount (C).n (fun b => b.r.c) :=
    ((repeatCount (T:=T) (w:=w) (U:=U) (cut:=cut)).short.left (Seven.siteBits*m)).of_le fun b => b.r.tail
  exact ⟨⟨fixed (i:=8) (by decide) (fun _ _ a => a.counts.high) h.tiny.bound,h⟩,
    ⟨fixed (i:=9) (by decide) (fun _ _ a => a.counts.middle) l.tiny.bound,l⟩,
    ⟨fixed (i:=10) (by decide) (fun _ _ a => a.counts.tail) t.tiny.bound,t⟩⟩
end Board
end BOne.Window
