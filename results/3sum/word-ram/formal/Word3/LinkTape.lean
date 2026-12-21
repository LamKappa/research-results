import Word3.LinkTask

/-! The host exposes only actual words in the protected prefix.
A ghost copy of the initial register file states the memory invariant.
All dynamic reads below must prove their address and word bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Task
variable {x : Task p m W} {D : Device} {y : Store} {q i : ℕ}

def Permanent (b : Orbit.Fixed p (25*m)) (x : Task p m W) (y : Store) :=
  x.J.State x.l x.v (x.Z b).1 y ∧ Schedule.Stored y x.J.M (candidate b x.a)

structure Input (b : Orbit.Fixed p (25*m)) (x : Task p m W) (D : Device) : Prop where
  high : x.J.tmp ≤ D.length+9
  index : D.input 5=x.j
  labels : ∃ y, Permanent b x y ∧ ∀ i, x.J.static i → D.input (i-9)=y i

def ctx (b : Orbit.Fixed p (25*m)) (W : ℕ) : Context (Task p m W) where
  n x := x.J.n
  first := 0
  fence x := x.F
  ready x D _ := Input b x D
  stable h _ := h

theorem quiet (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    Independent (ctx b W) := fun h => h

theorem areas (x : Task p m W) :
    60 ≤ header rankOrder ∧ header rankOrder+63 < reps rankOrder ∧
    reps rankOrder ≤ x.J.O ∧ x.J.O+4*x.J.total=x.J.M ∧
    x.J.M+x.J.size=x.J.B ∧ x.J.B ≤ x.J.rows ∧ x.J.rows+x.J.H*x.J.total ≤ x.J.ids ∧
    x.J.ids ≤ x.J.positions ∧ x.J.positions+3*x.J.n=x.J.tmp := by
  have h := x.J.field_order
  have e := x.J.arrays
  exact ⟨by unfold Rank.Deploy.header;omega,h.2.1,h.2.2.1,rfl,rfl,by omega,e.2.2,h.2.2.2.2.2.2.1,rfl⟩

theorem bounds (x : Task p m W) {i : ℕ} (hi : x.J.static i) : 9 ≤ i ∧ i < x.J.tmp := by
  have := x.areas
  unfold Job.static at hi
  omega

theorem Input.actual (h : Input b x D) (hi : x.J.static i)
    {z : ℤ} (read : ∀ m, Permanent b x m → m i=z) :
    i-9 < D.length ∧ D.input (i-9)=z := by
  obtain ⟨m,hm,e⟩ := h.labels
  have := x.bounds hi
  have := h.high
  exact ⟨by omega,(e _ hi).trans (read m hm)⟩

theorem visible {B s : ℕ} (hp : x.J.tmp ≤ B) (live : Permanent b x y)
    (cur : y 14 = x.j) : Host.point B s D (ctx b W) x y := by
  refine ⟨?_,cur,y,live,?_⟩
  · change x.J.tmp ≤ B-9+9
    omega
  · intro i hi
    have := (x.bounds hi).1
    change y (9+(i-9)) = y i
    rw [Nat.add_sub_of_le this]

theorem stable {B s : ℕ} (hp : x.J.tmp ≤ B) (h : Host.point B s D (ctx b W) x y)
    {u : Store} (e : Host.quiet B s y u) :
    Host.point B s D (ctx b W) x u := by
  have h0 : Input b x (Host.localDev D B s y) := h
  have := x.areas
  obtain ⟨m,hm,eq⟩ := h0.labels
  refine ⟨h0.high,(e 14 (by decide) (.inl le_rfl) (.inl (by omega))).trans h0.index,
    m,hm,?_⟩
  intro i hi
  have := x.bounds hi
  change u (9+(i-9)) = m i
  exact (e _ (by omega) (.inr (by unfold Job.static at hi;omega)) (.inl (by omega))).trans (eq _ hi)

end Task
end Word3.Probe.Link.Launch
