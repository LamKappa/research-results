import Word3.LinkDigits

/-! A block has fixed width log₂ p. Validity uses integer sums before
modular projection, including the partial final interval. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}

variable {A : Type} [Fintype A]
    {u v : (x : X) → Fin (n x) → A}

theorem plus_series [Add A] (h : Series C u) (k : Series C v) :
    Series C (N:=n) (fun x => u x + v x) := h.zip k (· + ·)

theorem minus_series [Sub A] (h : Series C u) (k : Series C v) :
    Series C (N:=n) (fun x => u x - v x) := h.zip k (· - ·)

omit [Fintype A] in
theorem neg_series [Neg A] (h : Series C u) :
    Series C (N:=n) (fun x => -u x) := h.map (-·)

variable {y g : (x : X) → Name p (d x)} {τ : (x : X) → Origin (d x)}

theorem blocks (h : Series C y) :
    Series C (N:=d) (fun x => blockBits p (y x)) := by
  constructor
  intro Y E π e j hj
  apply Ram.Static.pi
  intro t
  apply h.get e (fun w => finProdFinEquiv (j w,t))
  exact (NatFast.const E t.val).add ((NatFast.const E (Nat.log 2 p)).mul hj)

theorem direct_valid (w : Width C d) (ht : Series C τ) (h : Series C y) :
    Tests C (fun x => Probe.Valid p (τ x) (y x)) :=
  (every (ht.pair (blocks h)) w (fun z => originAt p z.1 + weightOf z.2 < p)).change fun _ => Iff.rfl

variable [Fact p.Prime]
    {r s : (x : X) → Direct p (d x)}

theorem raw_digits (h : Series C y) :
    Series C (N:=d) (fun x => digitRaw p (y x)) :=
  (blocks h).map (fun w => (weightOf w : ZMod p))

theorem direct_bias (p : ℕ) [NeZero p] (ht : Series C τ) :
    Series C (N:=d) (fun x => bias p (τ x)) :=
  ht.map (fun i => (originAt p i : ZMod p))

theorem direct_dig (ht : Series C τ) (h : Series C y) :
    Series C (N:=d) (fun x => dig p (τ x) (y x)) :=
  plus_series (direct_bias p ht) (raw_digits h)

theorem direct_right (hr : Series C r) (hs : Series C s) :
    Series C (N:=d) (fun x => right (r x) (s x)) :=
  hr.zip hs (fun a b => (b-a)/2)

theorem first_direct (ht : Series C τ) (hr : Series C r) (h : Series C y) :
    Series C (N:=d) (fun x => firstDirect (τ x) (r x) (y x)) :=
  minus_series (plus_series hr hr) (direct_dig ht h)

theorem desired {m : (x : X) → Probe.Static (g x)} (ht : Series C τ)
    (hr : Series C r) (hg : Series C g)
    (hs : Series C (N:=fun x => ell p (d x)) (fun x => fixedBits (g x) (m x))) :
    Series C (N:=d) (fun x => wanted (τ x) (g x) (r x) (m x)) := by
  have h := raw_digits (p:=p) (d:=d) hs
  have hb := direct_bias p ht
  exact direct_right (plus_series hr hr)
    (plus_series (plus_series (plus_series (plus_series hb hb) (raw_digits hg)) h) h)

omit [Fact p.Prime] in
theorem combined {m : (x : X) → Probe.Static (g x)} {u : (x : X) → Toggle (g x)}
    (hs : Series C (N:=fun x => ell p (d x)) (fun x => fixedBits (g x) (m x)))
    (ht : Series C (N:=fun x => ell p (d x)) (fun x => freeBits (g x) (u x))) :
    Series C (N:=fun x => ell p (d x)) (fun x => combine (g x) (m x) (u x)) := by
  apply (plus_series hs ht).change
  intro x
  funext i
  by_cases e : g x i = 0 <;> simp [fixedBits,freeBits,combine,e]

end Word3.Probe.Link
