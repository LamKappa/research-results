import Word3.LinkFree
import Word3.LinkFlags
import Word3.LinkCoding

/-! All four variable-length keys of a correction pass. The recorded physical
inputs suffice to compute them in polynomially many log-size operations.
No equality oracle on two packed lists is invoked. -/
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

abbrev AxisLane (α : Type) (p d k a v : ℕ) :=
  Lanes α (Direct p d) (Full p k a) (BandAll p k a) (Rank.Dig p v)

abbrev Payload (p d k a v : ℕ) :=
  Entry (Direct p d) (Full p k a) (BandAll p k a) (Rank.Dig p v)

structure FieldReads (C : Context X) {p k : ℕ} {a d v : X → ℕ}
    (f : (x : X) → Payload p (d x) k (a x) (v x)) : Prop where
  direct : Series C (N:=d) (fun x => (f x).1.1)
  hi : Series C (N:=a) (fun x => (f x).1.2)
  mid : Series C (N:=a) (fun x => (f x).2.1)
  tail : Series C (N:=v) (fun x => (f x).2.2)

theorem FieldReads.pull {v : X → ℕ}
    {f : (x : X) → Payload p (d x) k (a x) (v x)}
    {Y : Type} {E : Context Y} {π : Y → X}
    (h : FieldReads C f) (e : Embeds E C π) :
    FieldReads E (a:=a ∘ π) (d:=d ∘ π) (v:=v ∘ π) (fun y => f (π y)) :=
  ⟨h.direct.pull e,h.hi.pull e,h.mid.pull e,h.tail.pull e⟩

variable {α : Type} [Fact p.Prime] {v : X → ℕ}
  {b : Fixed p k}
  {ids : (x : X) → Fin (a x) → Fin b.batches}
  {R : (x : X) → Shifts.Rows (Fin (a x)) (ell p (d x)) k}
  {g : (x : X) → Name p (d x)} {t : (x : X) → Fin (a x) → Tag k}
  {τ : (x : X) → Origin (d x)}
  {L : (x : X) → AxisLane α p (d x) k (a x) (v x)}

local notation "ad" => (fun x => adapter p b (ids x) (R x) (g x) (t x))

theorem offer_fast (h : Blocks C b ids R g t) (w : Width C d)
    (u : X → α) (hv : FieldReads C (a:=a) (d:=d) (v:=v) (fun x => (L x).y (u x))) :
    NatFast C (fun x => (rightCode p (d x) k (a x)).value (offerKey (L x) (ad x) (u x))) := by
  let y := fun x => ((L x).y (u x)).1.2
  have he := src_gate (p:=p) (v:=y) hv.hi h
  exact word_right w h.width hv.direct (Ram.Static.const C true)
    (bit_symbol he) (src_word (p:=p) (v:=y) hv.hi h)

theorem ask_fast (h : Blocks C b ids R g t) (w : Width C d)
    (u : (x : X) → Request α (g x))
    (hv : FieldReads C (a:=a) (d:=d) (v:=v) (fun x => (L x).z (u x).1))
    (ht : Series C τ) (hg : Series C g)
    (hs : Series C (N:=fun x => ell p (d x)) (fun x => fixedBits (g x) (u x).2)) :
    NatFast C (fun x => (rightCode p (d x) k (a x)).value
      (askKey (L x) (ad x) (τ x) (g x) (u x))) := by
  let q := fun x => lock ((L x).z (u x).1)
  have he := row_gate (p:=p) (q:=q) hv.hi hv.mid h
  exact word_right w h.width (desired (m:=fun x => (u x).2) ht hv.direct hg hs)
    (bit_symbol he) (Ram.Static.const C true) (row_word (p:=p) (q:=q) hv.hi hv.mid h)

theorem known_fast (h : Blocks C b ids R g t) (w : Width C d) (wv : Width C v)
    (u : (x : X) → Query α (g x))
    (hr : FieldReads C (a:=a) (d:=d) (v:=v) (fun x => (L x).z (u x).1.1))
    (hv : FieldReads C (a:=a) (d:=d) (v:=v) (fun x => (L x).y (u x).2))
    (ht : Series C τ)
    (hs : Series C (N:=fun x => ell p (d x)) (fun x => fixedBits (g x) (u x).1.2)) :
    NatFast C (fun x => (leftCode p (d x) k (a x) (v x)).value
      (known (L x) (ad x) (τ x) (g x) (u x))) := by
  let q := fun x => lock ((L x).z (u x).1.1)
  let y := fun x => ((L x).y (u x).2).1.2
  have e := fixed_evaluation (p:=p) (q:=q) (v:=y) hr.hi hr.mid hv.hi h
  exact word_left w h.width wv
    (first_direct (p:=p) (d:=d) ht hr.direct hs)
    (e.map Prod.fst) (minus_series (e.map Prod.snd) hv.mid) (minus_series hr.tail hv.tail)

theorem ticket_fast (h : Blocks C b ids R g t) (w : Width C d) (wv : Width C v)
    (u : (x : X) → Ticket α (FreeStrings b.design (R x) (g x) (t x)) (g x))
    (hv : FieldReads C (a:=a) (d:=d) (v:=v) (fun x => (L x).x (u x).1))
    (hs : Series C (N:=fun x => ell p (d x)) (fun x => freeBits (g x) (u x).2.1))
    (hf : Series C (N:=a) (fun x => Loose b.design (R x) (g x) (t x) (u x).2.2)) :
    NatFast C (fun x => (leftCode p (d x) k (a x) (v x)).value
      (storedKey (L x) (ad x) (g x) (u x))) := by
  have e := extra_evaluation (p:=p) (b:=b) (u:=fun x => (u x).2.2)
    (R:=R) (g:=g) (t:=t) hf
  have tail : Series C (N:=v) (fun x => ((L x).x (u x).1).2.2 - (0 : Rank.Dig p (v x))) :=
    hv.tail.change fun _ => (sub_zero _).symm
  exact word_left w h.width wv
    (minus_series hv.direct (neg_series (raw_digits (p:=p) (d:=d) hs)))
    (minus_series hv.hi (e.map Prod.fst)) (minus_series hv.mid (e.map Prod.snd)) tail

end Word3.Probe.Link
