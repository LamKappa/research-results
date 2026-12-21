import Word3.LinkProbeUse

/-! Physical weight and descriptor fields shared between the rank and
terminal calls. Weight reads use the original representative on each side.
No assertion about the unused, non-representative positions is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1700
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 480000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W U κ k : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

variable {J : Job p rankOrder} {h l v phase loc base : ℕ}
    {P : Rank.Plan p J.dim h (l+v)} {f g : ℤ → ℤ} {mem : Store}

structure Band (J : Job p rankOrder) (W U loc base : ℕ) (f g : ℤ → ℤ) : Prop where
  left : ∀ a ∈ Grouped.keys J.x.A, (f a).natAbs ≤ (J.n+2)^U
  right : ∀ b ∈ Grouped.keys J.x.B, (g b).natAbs ≤ (J.n+2)^U
  low : J.tmp ≤ loc
  high : loc+(J.x.a+J.x.b) ≤ base
  short : loc ≤ (J.n+2)^W

structure Loaded (J : Job p rankOrder) (l v : ℕ) (P : Rank.Plan p J.dim h (l+v))
    (phase loc base : ℕ) (f g : ℤ → ℤ) (mem : Store) : Prop where
  fixed : J.Cache mem
  offsets : J.Offsets mem
  labels : J.Labels l v P mem
  counts : J.Counters h l v mem
  mode : mem (Task.H+12) = phase
  src : mem (Task.H+33) = loc
  pos : mem (Task.H+34) = base
  values : Weights J loc f g mem

omit [Fact p.Prime] in
theorem weights_from_positions
    (left : ∀ i : Fin J.x.a, mem (loc+i.val)=f (J.x.A i))
    (right : ∀ i : Fin J.x.b, mem (loc+J.x.a+i.val)=g (J.x.B i)) :
    Weights J loc f g mem := by
  constructor
  · intro a ha
    obtain ⟨i,rfl,e⟩ := Task.primary_ok ha
    rw [e,left]
  · intro a ha
    obtain ⟨i,rfl,e⟩ := Task.primary_ok ha
    rw [e,←Nat.add_assoc,right]

theorem Loaded.of_state (s : J.State l v P mem)
    (mode : mem (Task.H+12) = phase)
    (src : mem (Task.H+33) = loc) (pos : mem (Task.H+34)=base)
    (a : ∀ i : Fin J.x.a, mem (loc+i.val)=f (J.x.A i))
    (b : ∀ i : Fin J.x.b, mem (loc+J.x.a+i.val)=g (J.x.B i)) :
    Loaded J l v P phase loc base f g mem :=
  ⟨s.fixed,s.offsets,s.labels,s.counts,mode,src,pos,weights_from_positions a b⟩

theorem Loaded.of_panel (s : J.Panel l v P phase loc base f g mem) :
    Loaded J l v P phase loc base f g mem :=
  ⟨s.fixed,s.offsets,s.labels,s.counts,s.mode,s.weights,s.scratch,
    weights_from_positions s.left s.right⟩

theorem Band.of_panel (s : J.Panel l v P phase loc base f g mem)
    (bound : loc ≤ (J.n+2)^W) : Band J W 0 loc base f g := by
  refine ⟨?_,?_,s.start,(by rw [← Nat.add_assoc];exact s.limit),bound⟩
  · intro a _
    rcases s.binaryA a with ha|ha <;> simp [ha]
  · intro a _
    rcases s.binaryB a with ha|ha <;> simp [ha]

end Word3.Probe.Link.Launch

