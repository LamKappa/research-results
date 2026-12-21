import Word3.LinkProbeWarm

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

open Rank.Deploy Word3.Setup
variable {w : ℕ} {x : Prepare.Data T w} {q : Carry.Pattern (Scale.internal κ x.n)}
    {D : Device} {mem source : Store} {K j i : ℕ}

namespace Library
variable (L : Library T W)
set_option maxRecDepth 1024
set_option maxHeartbeats 160000

theorem each (size : Size x q W) (fit : (job x q).Fits D.words D.limit)
    (saved : Stored x q source)
    (space : (job x q).tmp + probeLimit L.probe.K x.z ≤ D.words)
    (word : (x.n+2)^Task.word L.probe ≤ D.limit) (hi : i < (job x q).t) :
    let J := job x q
    let Q := J.D.finish rankOrder J.h J.l (journal x q) i
    J.ProbePass source D.input D.length D.words D.limit J.l i Q.1 (L.check x)
      (J.D.tailChecks Q.1 Q.2 rankOrder) (L.price x) := by
  refine ⟨?_,fun _ _ _ => le_rfl⟩
  intro j hj _ m keep state _ idx safe
  exact probe_ready (D:=D) (i:=i) (j:=j) L.probe size fit saved
    space word hi keep state idx hj safe

theorem probes (size : Size x q W) (fit : (job x q).Fits D.words D.limit)
    (saved : Stored x q source)
    (space : (job x q).tmp + probeLimit L.leading x.z ≤ D.words)
    (word : (x.n+2)^L.degree ≤ D.limit) :
    (job x q).Probes source D.input D.length D.words D.limit (journal x q)
      (L.init x) (L.check x) (L.price x) :=
  ⟨L.warmup size fit saved
    ((Nat.add_le_add_left (Nat.add_le_add_right (le_max_left _ _) _) _).trans space)
    ((raised (size_two _) (le_max_left _ _)).trans word),
   fun _ hi => L.each size fit saved
    ((Nat.add_le_add_left (Nat.add_le_add_right (le_max_right _ _) _) _).trans space)
    ((raised (size_two _) (le_max_right _ _)).trans word) hi⟩

end Library
end Word3.Probe.Link.Launch
