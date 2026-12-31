import BOne.Origin
import Word3.RawFields

/-! Scale functions for terminal decoding and carry handling. The
argument p is retained when rounding the number of large groups. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 7200
set_option maxHeartbeats 480000
namespace BOne.Dims
open Word3 BOne.Size
variable {κ p m a n g : ℕ}

abbrev base := fixedBase
abbrev internal := Parameters.dimension
abbrev prefixRows (_p m : ℕ) := Seven.highBits*m
abbrev bandRows (_p m : ℕ) := Seven.siteBits*m
abbrev tailRows (_p m : ℕ) := Seven.siteBits*m
abbrev highRows (_p m v : ℕ) := high m v
abbrev lowRows (_p m v : ℕ) := middle m v
abbrev colorRows (_p m v : ℕ) := rest m v
abbrev cutoff := Parameters.cutoff
abbrev outer (p m a n : ℕ) := Nat.clog ((largest p m a)^invSlack) (n^(invSlack+1))
abbrev root (p m a v : ℕ) := level p m (a*v)
abbrev reserve := Seven.unit
abbrev factor := logCost

theorem base_ge (κ : ℕ) : 2 ≤ base κ := Parameters.base_pos
theorem digit_width (κ : ℕ) (hn : 1 < n) :
    internal κ n+1 ≤ (κ+2)*((n+2).log2+1) :=
  width_bound (base_ge κ) (positions (base_ge κ) hn κ).1 hn

variable [hp : Fact p.Prime]
abbrev Settings (κ p m a : ℕ) [Fact p.Prime] := Setup.Rig κ p m a

theorem large_fit (T : Settings κ p m a) (h : cutoff κ p m a ≤ n) :
    Fits p m (a*outer p m a n) invSlack n := by
  unfold cutoff Parameters.cutoff threshold at h
  exact Size.round hp.out T.settings.size constants.1 T.settings.positive T.stride
    (by omega) (by omega)

theorem size_ok (T : Settings κ p m a) (hn : cutoff κ p m a ≤ n) {x : Instance}
    (hx : Admissible x n κ g) :
    Size.Input x p m (a*outer p m a n) invSlack n order (base κ) κ (internal κ n) g :=
  T.settings.input T.stride hn hx

theorem outer_width {X : Type} {C : Ram.Context X} (T : Settings κ p m a)
    (r : Ram.NatFast C C.n) : Ram.Width C (fun x => outer p m a (C.n x)) :=
  Ram.Width.clog (r.pow (invSlack+1)) (Physical.Source.base T.settings T.stride)

end BOne.Dims

namespace Word3.Ram.Raw
variable {X : Type} {C : Context X} {I : X → Instance} {κ g : ℕ}
theorem insideBOne (r : Raw C I κ g) : Width C (fun x => BOne.Dims.internal κ (C.n x)) :=
  Width.log ((NatFast.const C 4).mul (r.size.pow κ)) (BOne.Dims.base_ge κ)
end Word3.Ram.Raw

namespace BOne.Setup.Rig
variable {κ p m k : ℕ} [hp : Fact p.Prime] (T : Rig κ p m k)
abbrev cfg := T
include T in
theorem psize : 512 ≤ p := by
  have e := T.settings.size
  have h : 2^(Seven.digits p-1) ≤ p := by
    rw [Seven.digits]
    exact (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hp.out.one_lt).le
  exact le_trans (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
    (by omega : 9 ≤ Seven.digits p-1)) h
end BOne.Setup.Rig
