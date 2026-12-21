import Word3.LinkEngine

/-! A single entry point for the three rank phases. It reads the
phase from the live word after the dense call, and only in phase 2
performs the correction sweep. -/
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
variable {x : Stage T W U} {D : Device} {mem out : Store} {K z : ℕ}

structure Platform (T : Routes.Kit κ p m k) (W U : ℕ) where
  dense : Engine T W U
  correction : Page.Engine T.block W U T.ready

namespace Platform
variable (p₀ : Platform T W U)

def need := max p₀.dense.need p₀.correction.need
def mark := Ram.Code.seq (.atom (.const 0 2)) (.atom (.bin 0 .sub (Task.H+12) 0))
def invoke (K : ℕ) :=
  Ram.Code.seq (p₀.dense.code K) (.seq mark (.test 0 (Page.code p₀.correction K) .skip))

def degree (K : ℕ) := p₀.dense.degree + Page.word p₀.correction K + (p₀.invoke K).size
def time (n z : ℕ) :=
  Ram.charge n (z^29369640) p₀.dense.power + Sheet.ticks n z p₀.correction.need + 39

theorem mark_run {phase : ℕ} (size : Task.H+12 < D.words)
    (h : D.words ≤ D.limit) (hp : phase ≤ 2) (flag : mem (Task.H+12) = phase) :
    ∃ n, Run D.input D.length D.words D.limit mark mem n 33 ∧
      (n 0=0 ↔ phase=2) ∧ ∀ i > 0, n i=mem i := by
  let u := Ram.set mem 0 2
  let y := Ram.set u 0 ((phase:ℤ)-2)
  have r₁ : Run D.input D.length D.words D.limit (.atom (.const 0 2)) mem u 16 :=
    .atom (by change 0 < D.words;omega) (by change Int.natAbs 2 ≤ D.limit;omega)
  have e : u (Task.H+12) = phase := (set_ne _ _ (by omega : Task.H+12 ≠ 0)).trans flag
  have r₂ : Run D.input D.length D.words D.limit (.atom (.bin 0 .sub (Task.H+12) 0)) u y 16 := by
    have z := Run.atom (input:=D.input) (r:=D.length) (s:=D.words) (w:=D.limit)
      (m:=u) (a:=.bin 0 .sub (Task.H+12) 0)
      (by simp only [Instr.access];omega)
      (by simp only [Instr.value,Op.eval,e,show u 0 = 2 from set_same ..];omega)
    simpa only [Instr.step,Instr.dest,Instr.value,Op.eval,e,show u 0 = 2 from set_same ..] using z
  exact ⟨_,r₁.seq r₂,by rw [show y 0 = _ from set_same ..];omega,
    fun _ _ => (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))⟩

end Platform
end Word3.Probe.Link.Launch
