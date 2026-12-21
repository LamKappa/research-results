import Word3.LinkOrigin

/-! Convert a gate with the current prefix into the exact start call. -/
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
    {D : Device} {mem source : Store} {K j i : ℕ}

private theorem warm_aux (b : Orbit.Fixed p (25*m)) (J : Job p rankOrder)
    (A : Rank.ScanRam.Evaluation) {h l : ℕ}
    (hh : h = highRows p m J.blocks) (hl : l = lowRows p m J.blocks)
    (test : ∀ y, J.unchanged source y →
      J.State (lowRows p m J.blocks) 0 (trace b J 0).1 y →
      y 6=(0:ℕ) → Ram.Fits D.limit y →
      J.score D.input D.length D.words D.limit A 0 (value b J 0 0 false) y) :
    ∀ y, J.unchanged source y → J.State l 0 (J.D.middle rankOrder h l) y →
      y (header rankOrder+12) = ↑(2:ℕ) → y 6=0 → Ram.Fits D.limit y →
      J.score D.input D.length D.words D.limit A 0 (report0 b J).total y := by
  subst h l
  intro y keep state _ idx safe
  rw [first_state, first_value] at test
  exact test y keep state idx safe

namespace Library
variable (L : Library T W)

theorem warmup (size : Size x q W) (fit : (job x q).Fits D.words D.limit)
    (saved : Stored x q source)
    (space : (job x q).tmp + probeLimit L.warm.K x.z ≤ D.words)
    (word : (x.n+2)^Task.word L.warm ≤ D.limit) :
    (job x q).Warmup source D.input D.length D.words D.limit
      ((job x q).D.middle rankOrder (job x q).h (job x q).l)
      (L.init x) (journal x q).total :=
  warm_aux (D:=D) (source:=source) T.block (job x q) (L.init x)
    (h:=(job x q).h) (l:=(job x q).l) rfl rfl
    (fun _ keep state idx safe =>
      probe_ready (D:=D) (j:=0) (x:=x) (q:=q) (i:=0) L.warm size fit saved
        space word (Nat.zero_le _) keep state idx (job x q).first_in safe)
end Library
end Word3.Probe.Link.Launch

