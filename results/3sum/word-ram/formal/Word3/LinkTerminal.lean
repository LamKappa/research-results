import Word3.LinkTerminalArea
import Word3.LinkLate
import Word3.LinkPrice

/-! Compile one fixed terminal program for each input and coefficient
width. The two are separate. All numerical bounds precede the input and
its carry, and all sources and weights are read from machine memory. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1700
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 480000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W U κ k : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

open Word3.Setup
variable {w : ℕ} {x : Prepare.Data T w} {q : Carry.Pattern (Scale.internal κ x.n)}
    {D : Device} {mem source : Store} {j i : ℕ}

theorem Size.mono {V : ℕ} (h : Size x q W) (e : W ≤ V) : Size x q V :=
  ⟨h.pos.trans e,h.blocks.trans (Nat.mul_le_mul_right _ e),
    h.address.trans (raised (size_two _) e)⟩

structure Terminal (T : Routes.Kit κ p m k) (w U : ℕ) where
  W : ℕ
  floor : 2 ≤ W
  size : ∀ x : Prepare.Data T w, ∀ q, Size x q W
  engine : Platform T W U

theorem terminal (T : Routes.Kit κ p m k) (w U : ℕ) :
    Nonempty (Terminal T w U) := by
  obtain ⟨V,h⟩ := size_exists T w
  obtain ⟨A⟩ := equipped T (max 2 V) U
  exact ⟨max 2 V,le_max_left ..,fun x q => (h x q).mono (le_max_right ..),A⟩

namespace Terminal
variable (A : Terminal T w U)

def K := A.engine.need
def body := A.engine.invoke A.K
def e := A.engine.clock
def eW := A.engine.degree A.K + rawDegree κ p
def cutoff := A.K

theorem code_size (x : Prepare.Data T w) : A.body.size ≤ (x.n+2)^A.eW := by
  have u : A.body.size ≤ A.engine.degree A.K := Nat.le_add_left .. 
  exact (Ram.fixed (size_two x.n) _).trans (raised (size_two _)
    (u.trans (Nat.le_add_right ..)))

theorem time (x : Prepare.Data T w) :
    A.engine.time x.n x.z ≤ Ram.charge x.n (x.z^29369650) A.e := by
  have t := A.engine.time_le x.n x.grid.pos
  have hz := relax x.grid.pos le_rfl (by decide : 29369640 ≤ 29369650)
  exact t.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hz 1))

theorem engine_width (wrd : (x.n+2)^A.eW ≤ D.limit) :
    (x.n+2)^A.engine.degree A.K ≤ D.limit :=
  (raised (size_two _) (Nat.le_add_right ..)).trans wrd

theorem fits (low : (job x q).tmp ≤ offset x.z)
    (space : 2*offset x.z ≤ D.words) (width : D.words ≤ D.limit)
    (wrd : (x.n+2)^A.eW ≤ D.limit) :
    (job x q).Fits D.words D.limit := by
  have u : offset x.z ≤ D.words := (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))).trans space
  have h : p ≤ offset x.z := relax x.grid.pos (Axes.one x.grid.p_le) (by decide)
  exact ⟨low.trans u,width,(raised (size_two _) (Nat.le_add_left ..)).trans wrd,
    h.trans (u.trans width),(label_bound x q).trans (u.trans width)⟩

theorem level (x : Prepare.Data T w) : offset x.z ≤ (x.n+2)^A.W :=
  (norm x.fitted).trans (raised (size_two _) A.floor)

end Terminal
end Word3.Probe.Link.Launch

