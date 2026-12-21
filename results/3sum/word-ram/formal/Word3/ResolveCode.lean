import Word3.ResolveAccess

/-! Pack the complete pair of projection labels injectively. The
    original input bound is unrelated to this auxiliary code width. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace Word3.Resolve
open Ram Probe.Axes Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {V : X → View T w}

variable {h l : ℕ}

def encode {p h l : ℕ} [NeZero p] (u : Rank.Dig p h × Rank.Dig p l) : ℤ :=
  ↑((Numbering.labels p h u.1).val * p^l + (Numbering.labels p l u.2).val)

theorem encode_inj : Function.Injective (encode (p:=p) (h:=h) (l:=l)) := by
  intro i j e
  unfold encode at e
  have h := Int.ofNat_inj.mp e
  obtain ⟨h₁,h₂⟩ := Kron.block_inj
    (Numbering.labels p l i.2).isLt (Numbering.labels p l j.2).isLt h
  exact Prod.ext ((Numbering.labels _ _).injective (Fin.ext h₁))
    ((Numbering.labels _ _).injective (Fin.ext h₂))

theorem encode_lt (u : Rank.Dig p h × Rank.Dig p l) : (encode u).natAbs < p^(h+l) := by
  rw [encode,Int.natAbs_natCast,Nat.pow_add]
  exact Kron.block_lt (Numbering.labels p h u.1).isLt (Numbering.labels p l u.2).isLt

theorem Fields.encode_fast {H L : X → ℕ}
    {f : (x : X) → Rank.Dig p (H x) × Rank.Dig p (L x)}
    (w : Fields C p H L f) (h : Width C H) (l : Width C L) :
    Fast C (fun x => encode (f x)) :=
  ((w.high.label h).mul (l.capacity p)).add (w.low.label l)

namespace View
variable (v : View T w)

theorem power_bound : p^(v.h+v.low) ≤ v.n^2 := by
  obtain ⟨_,hh,_,hl,_,ht⟩ := v.u.grid.dimensions
  have h₁ := Nat.mul_le_mul hh (Nat.mul_le_mul hl ht)
  rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add] at h₁
  have h₂ := Nat.pow_le_pow_left v.u.fitted.large 2
  rw [←Nat.pow_mul] at h₂
  exact h₁.trans ((Nat.pow_le_pow_right v.u.grid.pos (by decide)).trans h₂)

theorem key_bound (v : View T w) (u : Rank.Dig p v.h × Rank.Dig p v.low) :
    (encode u).natAbs ≤ v.n^2 := (encode_lt _).le.trans v.power_bound

def aCodes (i : Fin v.inst.a) := encode (v.tags.left (v.inst.A i))
def bCodes (i : Fin v.inst.b) := encode (v.tags.right (v.inst.B i))

end View

namespace Reads
variable (r : Reads C V)
include r

theorem labelsA : Source.Column C 2 (N:=fun x => (V x).inst.a) (fun x => (V x).aCodes) := by
  refine ⟨r.raw.size,r.raw.left,fun x => (r.raw.valid x).lengthA,?_,?_⟩
  · intro Y E π e i hi
    have u := r.pull e
    exact (u.left (i:=i) hi).encode_fast u.high u.low
  intro x i
  rw [r.eq]
  exact (V x).key_bound _

theorem labelsB : Source.Column C 2 (N:=fun x => (V x).inst.b) (fun x => (V x).bCodes) := by
  refine ⟨r.raw.size,r.raw.right,fun x => (r.raw.valid x).lengthB,?_,?_⟩
  · intro Y E π e i hi
    have u := r.pull e
    exact (u.right (i:=i) hi).encode_fast u.high u.low
  intro x i
  rw [r.eq]
  exact (V x).key_bound _

end Reads
end Word3.Resolve
