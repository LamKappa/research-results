import Word3.LinkBatch

/-! Both phases now share one closed instruction kernel. The compiler
selects a fixed number of registers, time exponent, and word exponent
before a pass, row count, or input value is given. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}

def metric (n z : ℕ) : Charges := ⟨fee n z,fee n z,fee n z,fee n z⟩

variable {s : X → Sample α b}

def Independent (C : Context X) :=
  ∀ {x D m n}, C.ready x D m → C.ready x D n

def Warmable (C : Context X) (s : X → Sample α b) (w : Kernel) (c : ℕ) :=
  ∀ z ≥ c, ∀ x D, Enough C z x D → ∀ base, C.fence x ≤ base →
    ((s x).leftTab base).stop ≤ D.words →
    Prepared (s x).L (s x).adapt (s x).τ (s x).g (s x).r (s x).l
      ((s x).rightTab base) ((s x).leftTab base) (s x).requestsN
      (s x).req (s x).η (s x).left (C.ready x D) D (C.fence x) w (metric (C.n x) z)

theorem Feed.compile (h : Feed C s) (low : C.first ≤ 40) (free : Independent C) :
    ∃ w c, Warmable C s w c := by
  obtain ⟨r,kr,hr⟩ := one_compile low h.right.count
    (fun x => (s x).rightWord) 40 le_rfl (fun e _ hj h' => (h.pull e).offer hj h')
  obtain ⟨l,kl,hl⟩ := one_compile low h.tickets
    (fun x => (s x).leftWord) 40 le_rfl (fun e _ hj h' => (h.pull e).store hj h')
  obtain ⟨q,kq,hq⟩ := one_compile low h.targets
    (fun x => (s x).queryWord) 30 (by decide) (fun e _ hj h' => (h.pull e).ask hj h')
  obtain ⟨u,ku,hu⟩ := two_compile low h.targets h.right.count
    (fun x => (s x).findWord) (fun e _ _ hi h' hj hj' => (h.pull e).find hi h' hj hj')
  obtain ⟨a,ha⟩ := h.radixR.word
  obtain ⟨d,hd⟩ := h.radixL.word
  refine ⟨⟨r,l,q,u⟩,kr+kl+kq+ku+a+d+44,?_⟩
  intro z hz x D ok base lo hi
  have hf := ok.size
  have p := ((s x).tables base).setup ((s x).rightRows base) ((s x).leftRows base)
    rfl rfl (by omega : 44 ≤ C.fence x) lo hi ok.short
    ((ha x).trans (ok.into (by omega : a ≤ z)).bound)
    ((hd x).trans (ok.into (by omega : d ≤ z)).bound)
  exact ⟨p,fun _ _ h _ => free h,(s x).rightRows base,(s x).leftRows base,(s x).reqOrder,
    hr z (by omega) x D ok,hl z (by omega) x D ok,hq z (by omega) x D ok,
    fun i hi j hj _ _ => hu z (by omega) x D ok i hi j hj⟩

theorem Feed.rate (h : Feed C s) (z : ℕ) :
    Tiny C.n (fun x => (metric (C.n x) z).rate
      (s x).r.width (s x).l.width (fee (C.n x) z)) := by
  have e := fee_tiny C.n z
  have d := ((Tiny.const C.n 4096).mul
    (((Tiny.const _ 1).add h.depthR.short.tiny).add h.depthL.short.tiny))
  exact ((((d.add e).add e).add e).add e).add e

end Word3.Probe.Link
