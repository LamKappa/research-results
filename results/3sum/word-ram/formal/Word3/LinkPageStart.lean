import Word3.LinkPagePay

/-! Copy the live rank registers and enter the private workspace. The
phase and the menu row need not be read here. All three algebraic
labels have already been installed, including a trial extension. -/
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

variable {s : ℕ}

theorem Ready.of_panel {phase : ℕ}
    (h : x.J.Panel x.task.l x.v (plan b x) phase x.sh.location x.sh.base x.fa x.fb mem)
    (r : Schedule.Stored mem x.J.M (candidate b x.task.a)) :
    Ready b x mem := by
  refine ⟨h.fixed,h.offsets,h.labels,h.counts,r,h.weights,h.scratch,?_,?_⟩
  · intro a ha
    obtain ⟨i,rfl,he⟩ := Task.primary_ok ha
    rw [he]
    exact h.left i
  · intro a ha
    obtain ⟨i,rfl,he⟩ := Task.primary_ok ha
    rw [he,←Nat.add_assoc]
    exact h.right i

theorem stable (h : Host.point x.sh.base s D (ctx b W U) x mem)
    {u : Store} (e : Host.quiet x.sh.base s mem u) :
    Host.point x.sh.base s D (ctx b W U) x u := by
  have h0 : Input b x (Host.localDev D x.sh.base s mem) := h
  obtain ⟨y,hy,eq⟩ := h0.read
  refine ⟨h0.bound,y,hy,?_⟩
  intro i hi
  have := HeldSlot.bounds _ hi
  exact (e (9+(i-9)) (by omega) (.inr (by omega)) (.inl (by omega))).trans (eq _ hi)

theorem before (h : Ready b x mem) (hs : x.sh.base ≤ D.words)
    (fit : Ram.Fits D.limit mem) :
    ∃ t, Run D.input D.length D.words D.limit Sheet.prologue mem (Sheet.start mem) t ∧ t ≤ 120 ∧
    Host.point x.sh.base s D (ctx b W U) x (Sheet.start mem) ∧ Sheet.start mem 0=x.sh.base ∧
    Ram.Fits D.limit (Sheet.start mem) ∧ ∀ i, x.task.J.static i →
      Link.moved mem Task.save i=mem i := by
  have := x.task.areas
  have hl : x.task.J.tmp ≤ x.sh.location := x.sh.lo
  have := x.sh.high
  obtain ⟨t,r,c,f⟩ := moves_run (D:=D) Task.save (by
    intro a h
    simp only [Task.save,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega) fit
  have run : Run D.input D.length D.words D.limit (.atom (.copy 0 (Task.H+34)))
      (Link.moved mem Task.save) (Sheet.start mem) 16 :=
    .atom ⟨by omega,by unfold Task.H;omega⟩ (f _)
  have keep (i : ℕ) (hi : x.task.J.static i) : Link.moved mem Task.save i=mem i := by
    unfold Job.static at hi
    apply moved_outside
    intro a h
    simp only [Task.save,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  refine ⟨_,r.seq run,?_,⟨?_,mem,h,?_⟩,?_,run.safe f,keep⟩
  · simp only [Task.save,List.length_cons,List.length_nil] at c
    omega
  · change x.sh.base ≤ x.sh.base-9+9;omega
  · intro i hi
    have := HeldSlot.bounds _ hi
    change Sheet.start mem (9+(i-9))=mem i
    rw [Nat.add_sub_of_le (by omega)]
    rcases hi with hi|hi
    · exact (set_ne _ _ (by omega)).trans (keep _ hi)
    · exact Sheet.start_same _ (by unfold J at hi;omega)
  · have hv := Sheet.start_same mem (by unfold Task.H;omega : 38 ≤ Task.H+34)
    unfold Sheet.start at hv ⊢
    rw [set_ne _ _ (by unfold Task.H;omega)] at hv
    exact (set_same ..).trans (hv.trans h.base)

end Page
end Word3.Probe.Link.Launch
