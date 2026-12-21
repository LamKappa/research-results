import Word3.PortWidths

/-! The first, second and output panels have different alphabets.
Each application uses exactly the fixed numbering in the program image. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Panel
open Ram Word3.Stream Word3.Stream.Rates ReadTable Transform Wiring
variable {X : Type} {C : Context X} {κ p m k i j a b c o : ℕ}
  {v e : X → ℕ}
variable [Fact p.Prime]

theorem left_address (L : Coding p m k i j a b c o) (hv : Width C v) (he : Width C e)
    {h : (x : X) → flat k (v x) → Dims.Head p (25*m)}
    {l : (x : X) → flat k (v x) → Dims.Leaf p (25*m)}
    {d : (x : X) → flat k (v x) → Dims.Band p (25*m)}
    {s : (x : X) → Tail p (e x)}
    (hh : Series C h) (hl : Series C l) (hd : Series C d) (hs : Series C s) :
    NatFast C (fun x => leftAddr L (h x) (l x) (d x) (s x)) := by
  have z₁ := left_port (p:=p) (m:=m) (k:=k) (i:=i) (j:=j) (a:=a) (b:=b) (c:=c) (o:=o) hv he
  have z₂ := (Series.axis hv.read hh hl hd).pack_auto hv L.srcA
  exact (z₁.add (z₂.mul (he.capacity p))).add (hs.label he)

theorem right_address (L : Coding p m k i j a b c o) (hv : Width C v) (he : Width C e)
    {l : (x : X) → flat k (v x) → Dims.Full p (25*m)}
    {d : (x : X) → flat k (v x) → Dims.Band p (25*m)}
    {q : (x : X) → flat k (v x) → FKey p m}
    {s : (x : X) → Tail p (e x)}
    (hl : Series C l) (hd : Series C d) (hq : Series C q) (hs : Series C s) :
    NatFast C (fun x => rightAddr L (l x) (d x) (q x) (s x)) := by
  have z₁ := right_port (p:=p) (m:=m) (k:=k) (i:=i) (j:=j) (a:=a) (b:=b) (c:=c) (o:=o) hv he
  have z₂ := (Series.axis hv.read hl hd hq).pack_auto hv L.srcB
  exact (z₁.add (z₂.mul (he.capacity p))).add (hs.label he)

theorem last_address (L : Coding p m k i j a b c o) (hv : Width C v) (he : Width C e)
    {h : (x : X) → flat k (v x) → Dims.Head p (25*m)}
    {z : (x : X) → flat k (v x) → Dims.Rest p (25*m)}
    {q : (x : X) → flat k (v x) → FKey p m}
    {s : (x : X) → Tail p (e x)}
    (hh : Series C h) (hz : Series C z) (hq : Series C q) (hs : Series C s) :
    NatFast C (fun x => address L (h x) (z x) (q x) (s x)) := by
  have z₁ := last_port (p:=p) (m:=m) (k:=k) (i:=i) (j:=j) (a:=a) (b:=b) (c:=c) (o:=o) hv he
  have : NeZero (Orbit.repMax p (25*m)) := ⟨by
    have hp := NeZero.pos p
    unfold Orbit.repMax
    positivity⟩
  have z₂ := (Series.axis hv.read hh hz hq).pack_auto hv L.dst
  exact (z₁.add (z₂.mul (he.capacity p))).add (hs.label he)

end Word3.Panel
