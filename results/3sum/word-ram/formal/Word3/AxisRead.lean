import Word3.AxisCast
import Word3.RawFields
import Word3.LinkDigits

/-! Operational interfaces between the large digit words, the direct
coordinate, fixed block symbols and the inverse conversion. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Axes
open Word3.Ram
variable {p m a u v w : ℕ}

variable {X : Type} {C : Context X} {count : X → ℕ} [Fact p.Prime]

theorem pack_groups {v : (x : X) → Direct p (count x*(u+w))}
    (hv : Series C v) :
    Series C (N:=count) (fun x => grouped p (count x) u w (v x)) :=
  hv.chunks.map (parts p u w)

theorem unpack_groups {v : (x : X) → Fin (count x) → Direct p u × Direct p w}
    (hv : Series C v) :
    Series C (N:=fun x => count x*(u+w)) (fun x => (grouped p (count x) u w).symm (v x)) :=
  (hv.map (parts p u w).symm).flatten

variable {e : (x : X) → Direct p (highRows p m (count x))}
    {b : (x : X) → Direct p (lowRows p m (count x))}
    {g : (x : X) → Direct p (directRows p m (count x))}
    {r : (x : X) → Full p (25*m) (count x)}
    {t : (x : X) → BandAll p (25*m) (count x)}

omit [Fact p.Prime] in
theorem read_direct (he : Series C e) :
    Series C (N:=fun x => directRows p m (count x)) (fun x => (highMap p m (count x) (e x)).1) := by
  have v := he.cast (n:=fun x => directRows p m (count x)+count x*(capH p m+capA p m))
    (fun x => high_eq p m (count x))
  apply (Series.initial (m:=fun x => directRows p m (count x))
    (n:=fun x => count x*(capH p m+capA p m)) v).change
  intro x
  exact (congrArg Prod.fst (move_fwd (high_eq p m (count x))
    (merge p (directRows p m (count x)) (count x) (capH p m) (capA p m)) (e x))).symm

theorem read_full (hc : Width C count) (he : Series C e) :
    Series C (N:=count) (fun x => (highMap p m (count x) (e x)).2) := by
  have v := he.cast (n:=fun x => directRows p m (count x)+count x*(capH p m+capA p m))
    (fun x => high_eq p m (count x))
  have g := Series.remaining (n:=fun x => count x*(capH p m+capA p m)) v
    (hc.directRows (p:=p) (m:=m)).read
  apply (pack_groups (count:=count) (u:=capH p m) (w:=capA p m) g).change
  intro x
  exact (congrArg Prod.snd (move_fwd (high_eq p m (count x))
    (merge p (directRows p m (count x)) (count x) (capH p m) (capA p m)) (e x))).symm

theorem restore_high (hc : Width C count) (hg : Series C g) (hr : Series C r) :
    Series C (N:=fun x => highRows p m (count x))
      (fun x => (highMap p m (count x)).symm (g x,r x)) := by
  have q := unpack_groups (u:=capH p m) (w:=capA p m) hr
  have f := hg.append q (hc.directRows (p:=p) (m:=m)).read
  apply (f.cast (n:=fun x => highRows p m (count x)) (fun x => (high_eq p m (count x)).symm)).change
  intro x
  exact (move_inv (high_eq p m (count x))
    (merge p (directRows p m (count x)) (count x) (capH p m) (capA p m)) (g x,r x)).symm

theorem read_band (hb : Series C b) :
    Series C (N:=count) (fun x => bandMap p m (count x) (b x)) := by
  have v := hb.cast (n:=fun x => count x*(capT p m+capJ p m)) (fun x => band_eq p m (count x))
  apply (pack_groups (count:=count) (u:=capT p m) (w:=capJ p m) v).change
  intro x
  exact (move_fwd (band_eq p m (count x)) (grouped p (count x) (capT p m) (capJ p m)) (b x)).symm

theorem restore_band (ht : Series C t) :
    Series C (N:=fun x => lowRows p m (count x)) (fun x => (bandMap p m (count x)).symm (t x)) := by
  have q := unpack_groups (u:=capT p m) (w:=capJ p m) ht
  apply (q.cast (n:=fun x => lowRows p m (count x)) (fun x => (band_eq p m (count x)).symm)).change
  intro x
  exact (move_inv (band_eq p m (count x)) (grouped p (count x) (capT p m) (capJ p m)) (t x)).symm

end Word3.Probe.Axes
