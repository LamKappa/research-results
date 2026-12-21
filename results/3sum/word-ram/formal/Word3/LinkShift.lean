import Word3.LinkMask

/-! Prefix counts are computed by bounded RAM loops. The logical
subcube indices are obtained by gathering the corresponding physical
bits of an ordinary integer. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}

variable {A : Type} [Fintype A] {v : (x : X) → Fin (n x) → A}

theorem width_sum (w : Width C n) (h : Series C v) (f : A → ℕ) :
    Width C (fun x => ∑ i, f (v x i)) := by
  have h0 : NatFast C (fun x => ∑ i, f (v x i)) :=
    NatFast.sum w.read w.short.tiny fun e i hi => h.get e i hi f
  exact ⟨h0,(w.short.right (univ.sup f)).of_le fun x => by
    have t := sum_le_card_nsmul (univ : Finset (Fin (n x))) (fun i => f (v x i))
      (univ.sup f) (fun i _ => le_sup (f:=f) (mem_univ (v x i)))
    rwa [card_univ,Fintype.card_fin,smul_eq_mul] at t⟩

theorem shift_width (w : Width C n) (h : Series C v) (f : A → ℕ)
    (i : (x : X) → Fin (n x)) (hi : NatFast C (fun x => (i x).val)) :
    Width C (fun x => shiftBy (fun j => f (v x j)) (i x)) := by
  have u : Width C (fun x => (i x).val) := ⟨hi,w.short.of_le (fun x => (i x).isLt.le)⟩
  have j : Series C (N:=fun x => (i x).val) (fun x j => v x (Fin.castLE (i x).isLt.le j)) :=
    ⟨fun {_ _ π} e k hk => h.get e (fun x => Fin.castLE (i (π x)).isLt.le (k x)) hk⟩
  exact width_sum u j f

def segment (w z offset : ℕ) : Binary w := fun i => ((z / 2^(offset+i.val) : ℕ) : ZMod 2)

theorem window (w : Width C n) {z : X → ℕ} (hz : NatFast C z) (len : ℕ) :
    Ram.Static C (fun x => segment len (z x) (n x)) := by
  apply Ram.Static.pi
  intro j
  apply Ram.Static.decode ZMod.val (ZMod.val_injective 2)
  have u := w.add (Width.const C j.val)
  apply (hz.fixedDigit u.read u.short 2 (by decide)).change
  intro x
  exact (ZMod.val_natCast _ _).symm

theorem segment_series (w : Width C n) (h : Series C v) (f : A → ℕ)
    {z : X → ℕ} (hz : NatFast C z) (len : ℕ) :
    Series C (N:=n) (fun x i => segment len (z x) (shiftBy (fun j => f (v x j)) i)) :=
  ⟨fun e i hi => window (shift_width (w.pull e) (h.pull e) f i hi) (e.nat hz) len⟩

variable {g : (x : X) → Binary (n x)} {z : X → ℕ}

theorem toggle_series (w : Width C n) (h : Series C g) (hz : NatFast C z) :
    Series C (N:=n) (fun x => freeBits (g x) (toggleAt (g x) (z x))) := by
  have a := segment_series w h (fun b => boolNat (b ≠ 0)) hz 1
  apply (h.zip a (fun b r => if b=0 then 0 else r 0)).change
  intro x
  funext i
  by_cases hi : g x i = 0 <;>
    simp [extract,toggleAt,freeBits,combine,hi,segment]
  rfl

theorem static_series (w : Width C n) (h : Series C g) (hz : NatFast C z) :
    Series C (N:=n) (fun x => fixedBits (g x) (staticAt (g x) (z x))) := by
  have a := segment_series w h (fun b => boolNat (b = 0)) hz 1
  apply (h.zip a (fun b r => if b=0 then r 0 else 0)).change
  intro x
  funext i
  by_cases hi : g x i = 0 <;>
    simp [extract,staticAt,fixedBits,combine,hi,segment]
  rfl

theorem weight_width (w : Width C n) (h : Series C g) :
    Width C (fun x => Shifts.weight (g x)) :=
  width_sum w h (fun b => if b=0 then 0 else 1)

theorem static_size (w : Width C n) (h : Series C g) :
    NatFast C (fun x => Fintype.card (Probe.Static (g x))) :=
  ((w.sub (weight_width w h).read).capacity 2).change fun x => (static_count (g x)).symm

theorem toggle_size (w : Width C n) (h : Series C g) :
    NatFast C (fun x => Fintype.card (Toggle (g x))) :=
  ((weight_width w h).capacity 2).change fun x => (toggle_count (g x)).symm

end Word3.Probe.Link
