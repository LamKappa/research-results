import BOne.ChildFire

/-! The child workspace can be reused once the four words at each
target have been copied. Only this compact array remains live. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
namespace Child
open Word3.Ram.Relocate Word3.Probe.Link
variable (A : Child κ w)
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {n B : X → ℕ} {u : X → Instance}

def band (n : X → ℕ) (u : X → Instance) (x : X) := length u x+A.arena (n x)

theorem band_fast (h : Source C n u) : NatFast C (A.band n u) := h.length.add (A.alloc h)

theorem do_copy (h : Source C n u) (ok : ∀ x, Admissible (u x) (n x+2) (κ+3) w)
    (hb : NatFast C B) (g : Fill.Free C B (A.band n u)) :
    Does C (fun x => A.time (n x)+length u x) (Done C B (A.band n u) (A.output n u)) := by
  let k := fun x => B x+length u x
  have src : Fill.Free C k (A.arena ∘ n) :=
    sub g (fun _ => Nat.le_add_right ..) (fun _ => (Nat.add_assoc ..).le)
  have dst : Fill.Free C B (length u) :=
    sub g (fun _ => le_rfl) (fun _ => Nat.add_le_add_left (Nat.le_add_right ..) _)
  have run := A.fill h ok (hb.add h.length) src
  let H := holding C (dest k n) (N:=length u) (A.output n u)
  have e := forget C (dest k n) (N:=length u) (A.output n u)
  have v : NatFast C (dest k n) := (hb.add h.length).add h.gate
  have y : Fill.Free H B (length u) := keep_free (N:=length u) (A.output n u) dst
    fun _ => .inl (Nat.le_add_right ..)
  have draw := Fill.start (f:=A.output n u) y (e.nat hb) (e.nat h.length)
    (from_hold (A.small h ok) v)
  refine run.seq draw (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro x D m z _ r
    obtain ⟨l,a⟩ := src.place r.1
    refine ⟨r.1,l.trans (Nat.le_add_right ..),?_,r.2.2⟩
    unfold dest
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (Nat.add_le_add_left (A.span (ok x)) _) _).trans a
  · intro x D m z y _ r b
    refine ⟨b.1.1,?_,b.2.2⟩
    intro i t w
    have l : i < B x ∨ k x ≤ i := w.imp_right fun c =>
      (Nat.add_le_add_left (Nat.le_add_right ..) _).trans c
    have a : i < k x ∨ k x+(A.arena ∘ n) x ≤ i :=
      w.imp (fun c => c.trans_le (Nat.le_add_right ..)) (fun c => (Nat.add_assoc ..).le.trans c)
    exact (b.2.1 i t l).trans (r.2.1 i t a)

theorem compiled (h : Source C n u) (ok : ∀ x, Admissible (u x) (n x+2) (κ+3) w) :
    Paid C (A.band n u) (A.time ∘ n) (M:=length u) (A.output n u) := by
  have raw : Can C (A.band n u) (fun x => A.time (n x)+length u x)
      (N:=length u) (A.output n u) := by
    intro Y E π e b hb g
    exact A.do_copy (h.pull e) (fun _ => ok _) hb g
  refine ⟨fun _ => Nat.le_add_right ..,A.small h ok,raw.factor 2 ?_⟩
  intro x
  rw [two_mul]
  exact Nat.add_le_add_left ((A.span (ok x)).trans (A.bigger _)) _

end Child
end BOne.Single
