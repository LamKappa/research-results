import Word3.LinkDirect

/-! Packing fixed-size symbols into polynomial-range keys. Number of
blocks and tail length are variable, and every exponent is built by a loop. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes
variable [Fact p.Prime] {v : X → ℕ}
    {y : (x : X) → Direct p (d x) × Inter (Fin (a x)) (Groups k)}
    {z : (x : X) → Entry (Direct p (d x)) (Full p k (a x))
      (BandAll p k (a x)) (Rank.Dig p (v x))}

theorem positive_codec {A : Type} [Nonempty A] (c : Codec A) : 0 < c.radix := by
  obtain ⟨i⟩ := (inferInstance : Nonempty A)
  exact Nat.zero_lt_of_lt (c.code i).isLt

theorem word_right (wd : Width C d) (wa : Width C a)
    (r : Series C (N:=d) (fun x => (y x).1))
    (s : Ram.Static C (fun x => (y x).2.1))
    (t : Ram.Static C (fun x => (y x).2.2.1))
    (b0 : Series C (N:=a) (fun x => (y x).2.2.2)) :
    NatFast C (fun x => (rightCode p (d x) k (a x)).value (y x)) := by
  let c := Codec.vec (192632*k) (Codec.axis slotIndex Codec.bit)
  have h := vec_code b0 wa c (positive_codec c)
  have u := h.add ((wa.capacity c.radix).mul (t Codec.bit.value))
  have z' := u.add (((NatFast.const C 2).mul (wa.capacity c.radix)).mul (s Codec.bit.value))
  exact z'.add (((NatFast.const C 2).mul ((NatFast.const C 2).mul
    (wa.capacity c.radix))).mul (word_direct wd r))

theorem word_left (wd : Width C d) (wa : Width C a) (wv : Width C v)
    (r : Series C (N:=d) (fun x => (z x).1.1))
    (s : Series C (N:=a) (fun x => (z x).1.2))
    (t : Series C (N:=a) (fun x => (z x).2.1))
    (u : Series C (N:=v) (fun x => (z x).2.2)) :
    NatFast C (fun x => (leftCode p (d x) k (a x) (v x)).value (z x)) := by
  let cf := (sliceCode p (242560*k)).pair (sliceCode p (71104*k))
  let cb := (sliceCode p (39328*k)).pair (sliceCode p (143200*k))
  have l := (vec_code s wa cf (positive_codec cf)).add
    ((wa.capacity cf.radix).mul (word_direct wd r))
  have h := (word_direct wv u).add
    ((wv.capacity p).mul (vec_code t wa cb (positive_codec cb)))
  exact h.add (((wa.capacity cb.radix).mul (wv.capacity p)).mul l)

end Word3.Probe.Link
