import Word3.LinkStagePort

/-! A coordinate-free transfer statement for the same physical array.
It permits the index cast from k times the depth to the stored number
of blocks without changing a register. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

variable {U : ℕ}
variable {κ k : ℕ} {T : Routes.Kit κ p m k}

namespace Pad
variable {a t : ℕ}

def Package (s : Serial p b) (L : Physical p m a ℤ t)
    (input : Instance) (fa fb : ℤ → ℤ) (site limit : ℕ) (mem : Store) :=
  ∃ F : Table p m a,
    Seeded b (candidate b a) L fa fb s
      (Nat.le_of_lt_succ (selected p m a t).isLt) F ∧
    (∀ c ∈ Grouped.keys input.C, ∀ e : Rank.Dig p (highRows p m a),
      mem (site + primaryIndex input.C c * p^highRows p m a +
        (Numbering.labels p (highRows p m a) e).val) = F (c, highMap p m a e)) ∧
      ∀ q, (F q).natAbs ≤ limit

theorem self_extend (u : ℕ) (x : Rank.Dig p u) :
    extend p (le_refl u) x=x := by
  funext i
  exact extend_at (le_refl u) x i

end Pad

namespace Stage
variable {x : Stage T W U} {K : ℕ} {out : Store}

theorem package (h : x.Written (x.sh.base+K) out) :
    Pad.Package T.serial x.data x.J.x x.sh.fa x.sh.fb (x.sh.base+K) x.sh.initial out := by
  refine ⟨x.dense.result,Seed.supplied T x.dense.data x.sh.fa x.sh.fb x.dense.level,?_,?_⟩
  · intro c hc e
    have q := h c hc (highMap p m x.a e).1 (highMap p m x.a e).2
    change out (x.sh.base+K+(primaryIndex x.J.x.C c * p^highRows p m x.a +
      (Numbering.labels p (highRows p m x.a)
        ((highMap p m x.a).symm (highMap p m x.a e))).val)) = _ at q
    rw [AddEquiv.symm_apply_apply,←Nat.add_assoc] at q
    exact q
  · rintro ⟨c,g,f⟩
    exact x.dense.magnitude c g f

end Stage
namespace Task
variable (x : Task p m W) (b : Orbit.Fixed p (25*m)) (next : Bool)

theorem expanded_eq :
    Pad.expanded (x.installed b next) (le_refl x.h) (le_refl x.l) =
    x.old := by
  unfold Pad.expanded
  rw [x.current_high,x.current_band]
  have e {a : ℕ} (g : Rank.Dig p x.J.dim →ₗ[ZMod p] Rank.Dig p a) :
      (Pad.extend p (le_refl a)).comp g=g :=
    LinearMap.ext (fun y => Pad.self_extend a (g y))
  rw [e,e]

theorem labels_eq :
    Pad.labels x.J.D (x.installed b next) (le_refl x.h) (le_refl x.l) =
      (x.table b next).L := by
  unfold Pad.labels
  rw [x.expanded_eq,x.current_tail]
  rfl

end Task
end Word3.Probe.Link.Launch
