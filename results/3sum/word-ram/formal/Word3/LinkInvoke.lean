import Word3.LinkMarked

/-! The same code covers every charged rank panel. In phases zero
and one the already exact matrix passes through unchanged. In phase
two the chosen-level sweep is invoked on that same matrix. -/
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
namespace Platform
variable (p₀ : Platform T W U)

theorem early {phase : ℕ} (r : p₀.Room x D K)
    (live : x.Ready mem) (safe : Ram.Fits D.limit mem)
    (hp : phase < 2) (flag : mem (Task.H+12) = phase) (noTail : x.t=0) :
    x.J.emitFixed D.input D.length D.words D.limit (p₀.invoke K)
      (p₀.time x.J.n x.dense.z) K x.sh.base x.plan x.sh.fa x.sh.fb mem := by
  obtain ⟨u,v,t,tm,h,h₀,c,rfl,frame,data,hm⟩ :=
    p₀.step r live safe hp.le flag
  have q : v 0 ≠ 0 := fun e => hp.ne (hm.mp e)
  have run : Run D.input D.length D.words D.limit
      (.test 0 (Page.code p₀.correction K) .skip) v v (1+3) :=
    .test (by have := r.space;have := r.min;have := p₀.dense.min;unfold need at *;omega)
      (by rw [ite_eq_right q]; exact .skip)
  exact ⟨_,_,h.seq (h₀.seq run),by unfold time;omega,Stage.zero_returned noTail data,frame⟩

theorem late {y : Page p m W U} (dims : Page.FullSize T y)
    (r : p₀.Room (y.stage T dims) D K)
    (ready : Page.Ready T.block y mem) (safe : Ram.Fits D.limit mem)
    (flag : mem (Task.H+12)=2)
    (cr : Page.Room y p₀.correction K (y.stage T dims).dense.z D) :
    Achieves D (p₀.invoke K) mem (p₀.time y.J.n (y.stage T dims).dense.z) fun u =>
      y.J.returnedFixed (Page.plan T.block y) (y.sh.base+K) y.fa y.fb u ∧
        y.Kept mem u ∧ Ram.Fits D.limit u := by
  obtain ⟨u,v,t,tm,h,h₀,c,rfl,frame,data,hm⟩ :=
    p₀.step r (Page.Ready.stage dims ready) safe (phase:=2) le_rfl flag
  have fr := Page.caller_frame dims frame
  have use := Page.seed_at dims data
  obtain ⟨_,n,t',run,hc,post,kept,fn'⟩ :=
    Page.corrected p₀.correction cr (ready.move cr.fit fr) use (h₀.safe (h.safe safe))
  have test : Run D.input D.length D.words D.limit
      (.test 0 (Page.code p₀.correction K) .skip) v n (t'+3) :=
    .test (by have := r.space;have := r.min;have := p₀.dense.min;unfold need at *;omega)
      (by rw [ite_eq_left (hm.mpr rfl)]; exact run)
  refine ⟨_,_,h.seq (h₀.seq test),?_,post,fr.trans kept,fn'⟩
  change t ≤ Ram.charge y.J.n ((y.stage T dims).dense.z^29369640) p₀.dense.power at c
  change t' ≤ Sheet.ticks y.J.n (y.stage T dims).dense.z p₀.correction.need at hc
  unfold time;omega

end Platform
end Word3.Probe.Link.Launch
