import Word3.LinkKeepPage

/-! End of the sparse path. The dense pass is a separate, explicitly
charged caller. A single sequence runs it and the correction, then
returns the exact weighted cells and preserves both caller regions. -/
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

variable {K z : ℕ} {hb : Axes.Ready b} {s : Serial p b}

structure Room (x : Page p m W U) (g : Engine b W U hb) (K z : ℕ) (D : Device) : Prop where
  min : g.need ≤ K
  fence : x.task.F = K
  grid : Grid p m x.task.a z
  population : Axes.Input x.task.J.D z
  large : z^(Scale.reserve-1) ≤ x.task.J.n
  tail : x.v ≤ tailRows p m x.task.a
  accepted : x.sh.passed b x.trial
  scratch : x.sh.base + (K+x.task.volume+z^26604804) ≤ D.words
  width : (x.task.J.n+2)^word g K ≤ D.limit
  fit : x.J.Fits D.words D.limit
  stride : x.J.h=x.task.h

def SeedAt (x : Page p m W U) (s : Serial p b) (K : ℕ) (mem : Store) :=
  ∃ F : x.task.Address → ℤ, x.Seed s F ∧ x.task.Display (x.sh.base+K) mem F ∧
    ∀ q, x.task.matrix.valid q → (F q).natAbs ≤ x.sh.initial

theorem corrected (g : Engine b W U hb) (room : x.Room g K z D)
    (h : Ready b x mem) (init : x.SeedAt s K mem) (fit : Ram.Fits D.limit mem) :
    (code g K).size ≤ D.limit ∧
    Achieves D (code g K) mem (Sheet.ticks x.J.n z g.need) fun n =>
      x.J.returnedFixed (plan b x) (x.sh.base+K) x.fa x.fb n ∧ x.Kept mem n ∧
      Ram.Fits D.limit n := by
  obtain ⟨F,seed,table,mag⟩ := init
  obtain ⟨c,hc⟩ := run g room.min room.fence room.grid room.population room.large room.tail
    room.accepted room.scratch room.fit.width room.width h fit table mag
  refine ⟨c,hc.imp ?_⟩
  rintro n ⟨answer,frame,fn'⟩
  exact ⟨fixed_readout hb room.grid.pbig seed room.stride answer,
    ⟨frame.1,fun _ hi ht => frame.2.1 _ hi (.inl ht)⟩,fn'⟩

theorem together (g : Engine b W U hb) (room : x.Room g K z D)
    (h : Ready b x mem) (fit : Ram.Fits D.limit mem) {dense : Ram.Code} {cost : ℕ}
    (start : Achieves D dense mem cost fun u => x.Kept mem u ∧ x.SeedAt s K u) :
    Achieves D (.seq dense (code g K)) mem (cost + Sheet.ticks x.J.n z g.need + 1) fun n =>
      x.J.returnedFixed (plan b x) (x.sh.base+K) x.fa x.fb n ∧ x.Kept mem n ∧
      Ram.Fits D.limit n := by
  obtain ⟨u,t₁,r₁,c₁,frame,seed⟩ := start
  obtain ⟨_,n,t₂,r₂,c₂,answer,frame',fn'⟩ :=
    corrected g room (h.move room.fit frame) seed (r₁.safe fit)
  exact ⟨_,_,r₁.seq r₂,by omega,answer,frame.trans frame',fn'⟩

theorem emit (g : Engine b W U hb) (room : x.Room g K z D)
    (h : Ready b x mem) (fit : Ram.Fits D.limit mem) {dense : Ram.Code} {cost : ℕ}
    (start : Achieves D dense mem cost fun u => x.Kept mem u ∧ x.SeedAt s K u) :
    x.J.emitFixed D.input D.length D.words D.limit (.seq dense (code g K))
      (cost + Sheet.ticks x.J.n z g.need + 1) K x.sh.base (plan b x) x.fa x.fb mem := by
  obtain ⟨u,t,run,ct,answer,keep,_⟩ := together g room h fit start
  exact ⟨u,t,run,ct,answer,keep⟩

end Page
end Word3.Probe.Link.Launch
