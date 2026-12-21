import Word3.RankSelectorPrice

/-! The permanent prefix includes the primary lists, shift table, field
construction and every projection vector. The C and flag passes use it
in turn. We upper-bound even their sum before setting a single cap. -/
set_option autoImplicit false
namespace Word3.Rank.Deploy.Job
open Word3.Ram CellRam
variable {X : Type} {p k K v s : ℕ} [hp : Fact p.Prime] {J : Job p k}

theorem entries_le_tmp (J : Job p k) : J.H ≤ J.tmp := by
  have h : J.H ≤ FieldRam.space p J.dim (2*k) :=
    ApplyRam.height_le _ (Nat.succ_pos _)
  unfold tmp positions ids ApplyRam.words ApplyRam.output ApplyRam.source
  omega

def rawTime (J : Job p k) := Raw.statedTime p J.b J.κ (2*k) J.n

theorem tmp_le (valid : J.Valid) (size : J.size ≤ J.n) :
    J.tmp ≤ (128+k) + 10*J.n + 4*J.total + 2*J.rawTime := by
  have h : max (Raw.slot p (2*k)+1) (ApplyRam.words p J.dim (2*k) J.total) ≤ J.rawTime :=
    (Raw.resources p J.b J.κ (2*k) J.d (n:=J.n) (N:=J.total)
      (J.size_rows valid)).2.1.trans (Raw.polylog_bound p (2*k) valid.base valid.count)
  have shape : J.B = 128+k+3*J.n+4*J.total+J.size := rfl
  unfold tmp positions ids
  omega

def envelope (J : Job p k) (v : ℕ) :=
  J.scratchEnd + (J.n + J.n*p^J.h + v) + (2*p+2*p^k+4)*J.n + J.power

structure Area (J : Job p k) (K v s : ℕ) : Prop where
  base : J.tmp ≤ s
  table : J.tmp+(2*p+2*p^k+4)*J.n ≤ s
  flags : J.tmp+J.power ≤ s
  placed : J.scratchEnd + (K + J.x.c*p^J.h + v) ≤ s

theorem area (valid : J.Valid) (small : K ≤ J.n) (room : J.envelope v ≤ s) :
    J.Area K v s := by
  have h := Nat.mul_le_mul_right (p^J.h) valid.admissible.lengthC
  have pre : J.tmp ≤ J.scratchEnd := by unfold scratchEnd;omega
  unfold envelope at room
  constructor <;> omega

namespace Rates
variable {F : X → Job p k} {M : X → ℕ}

theorem temporary (R : Rates F M) (size : ∀ x, (F x).size ≤ (F x).n) :
    Clock (count F) M (fun x => (F x).tmp) :=
  ((((Clock.const (count F) M (128+k)).add (R.length.left 10)).add (R.all.left 4)).add
    (R.raw.left 2)).of_le (fun x => tmp_le (R.valid x) (size x))

theorem storage (R : Rates F M) (size : ∀ x, (F x).size ≤ (F x).n) :
    Clock (count F) M (fun x => (F x).envelope (M x)) := by
  have htemp := R.temporary size
  have table : Clock (count F) M (fun x => (F x).scratchEnd) :=
    ((((htemp.extra 64).add (R.length.left 3)).add (R.all.left 6))).add (R.entries.num (stride p k))
  have ext : Clock (count F) M M := Clock.below _ (fun _ => Nat.le_succ _)
  have power : Clock (count F) M (fun x => (F x).power) :=
    Clock.below _ (fun x => (R.label x).trans (Nat.le_succ _))
  exact ((table.add ((R.length.add R.entries).add ext)).add
    (R.length.left (2*p+2*p^k+4))).add power

end Rates
end Word3.Rank.Deploy.Job
