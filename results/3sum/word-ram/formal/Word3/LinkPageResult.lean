import Word3.LinkMatchCell
import Word3.RankPanelPadded

/-! Mathematical and machine readout on one stored dense seed. The
correction loop supplies all first-position rows in the identical
layout required for the downstream histogram. -/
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
namespace Page
variable {x : Page p m W U} {D : Device} {mem : Store}
  {Y : Type} {E : Context Y} {π : Y → Page p m W U} {a f : Y → ℕ}

variable {s : Serial p b} {seed : x.task.Address → ℤ} {K : ℕ}

def Seed (x : Page p m W U) (s : Serial p b) (seed : x.task.Address → ℤ) :=
  Seeded b (candidate b x.task.a) (panel b x).L x.fa x.fb s (below b x) seed

def readout (x : Page p m W U) (b : Orbit.Fixed p (25*m)) :=
  x.task.J.D.weighted (plan b x)

theorem panel_cell {α : Type} (q : Link.Panel α b) (fa fb : α → ℤ) {j : ℕ}
    (hj : j ≤ q.len) (s : Serial p b) (hb : Certified p b) (hp : 4 < p)
    (buf : q.Cell → ℤ) (hs : Seeded b q.R q.L fa fb s hj buf)
    (c : α) (hc : c ∈ q.L.target) (e : Direct p q.d) (f : Full p (25*m) q.a) :
    q.result hj fa fb buf (c,e,f) = Probe.Cell q.L fa fb c e f :=
  all_cells b q.R q.L q.rightCodec q.leftCodec fa fb s hj hb hp buf hs c hc e f

theorem exact_cell (valid : Axes.Ready b) (hp : 4 < p) (hs : x.Seed s seed)
    (c : ℤ) (hc : c ∈ Grouped.keys x.J.x.C) (e : Rank.Dig p x.task.h) :
    x.sh.answer b x.trial seed (c,highMap p m x.task.a e) =
      x.readout b c e x.fa x.fb := by
  let q := panel b x
  have h := panel_cell q x.fa x.fb (below b x) s valid.certified hp seed hs c hc
    (highMap p m x.task.a e).1 (highMap p m x.task.a e).2
  exact h.trans (Task.weighted x.task b x.trial c e x.fa x.fb)

theorem returned (valid : Axes.Ready b) (hp : 4 < p) (hs : x.Seed s seed)
    (done : x.task.Display (x.sh.base+K) mem (x.sh.answer b x.trial seed)) :
    x.J.returned (plan b x) (x.sh.base+K) x.fa x.fb mem := by
  intro i hi e
  have hc := Grouped.key_mem x.J.x.C i
  have h := done (x.J.x.C i) hc e
  rw [primary_index _ _ hi] at h
  exact h.trans (exact_cell valid hp hs _ hc e)

theorem fixed_readout (valid : Axes.Ready b) (hp : 4 < p) (hs : x.Seed s seed)
    (full : x.J.h = x.task.h)
    (done : x.task.Display (x.sh.base+K) mem (x.sh.answer b x.trial seed)) :
    x.J.returnedFixed (plan b x) (x.sh.base+K) x.fa x.fb mem := by
  intro i hi e
  rw [full]
  exact returned valid hp hs done i hi e

end Page
end Word3.Probe.Link.Launch
