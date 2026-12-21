import Word3.LinkWires

/-! Entry and exit for the concrete correction call. K is shared with
the dense backend. The caller can leave other live data between the
weights and the matrix, and non-primary target rows remain unchanged. -/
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

namespace Sheet
variable {x : Sheet p m W U} {D : Device} {mem : Store} {next : Bool}

variable {z K : ℕ} {hb : Axes.Ready b} {seed : x.task.Address → ℤ}

def volume (x : Sheet p m W U) (K z : ℕ) := K+x.task.volume+z^26604804

def answer (x : Sheet p m W U) (b : Orbit.Fixed p (25*m)) (next : Bool)
    (seed : x.task.Address → ℤ) : x.task.Address → ℤ :=
  (panel b next x).result (below b next x) x.fa x.fb seed

def preserved (x : Sheet p m W U) (K z : ℕ) (m n : Store) :=
  x.task.J.intact m n ∧
  (∀ i, x.task.J.tmp ≤ i → i<x.base ∨ x.base+x.volume K z ≤ i → n i=m i) ∧
  (∀ j < x.task.volume, (∀ q, x.task.matrix.valid q → j ≠ x.task.matrix.atWord q) →
    n (x.base+K+j) = m (x.base+K+j))

def code (g : Engine b W U next hb) (K : ℕ) := wrap (g.code K)
def word (g : Engine b W U next hb) (K : ℕ) :=
  g.need + (2*U+17) + (code g K).size
def ticks (n z e : ℕ) := Host.writeTime (z^29369406) (fee n e) + 208

theorem run (g : Engine b W U next hb) (need : g.need ≤ K) (fix : x.task.F=K)
    (grid : Grid p m x.task.a z) (pop : Axes.Input x.task.J.D z)
    (growth : z^(Scale.reserve-1) ≤ x.task.J.n)
    (len : x.task.length next ≤ tailRows p m x.task.a) (cheap : x.passed b next)
    (room : x.base+x.volume K z ≤ D.words) (hw : D.words ≤ D.limit)
    (width : (x.task.J.n+2)^word g K ≤ D.limit)
    (labels : tag b x mem) (cur : mem 6=x.task.j) (fit : Ram.Fits D.limit mem)
    (init : x.task.Display (x.base+K) mem seed)
    (mag : ∀ q, x.task.matrix.valid q → (seed q).natAbs ≤ x.initial) :
    (code g K).size ≤ D.limit ∧
    Achieves D (code g K) mem (ticks x.task.J.n z g.need) fun n =>
      x.task.Display (x.base+K) n (x.answer b next seed) ∧ x.preserved K z mem n ∧
      Ram.Fits D.limit n := by
  have := x.task.areas
  have := x.lo
  have := x.high
  have hl : 38 ≤ x.base := by omega
  have hs : K+x.task.volume ≤ x.volume K z := Nat.le_add_right .. 
  have hk := g.min.trans need
  have degree {i : ℕ} (h : i≤word g K) :=
    (raised (size_two (x.task.J.n)) h).trans width
  have bound := (Ram.fixed (size_two (x.task.J.n)) (code g K).size).trans
    (degree (by unfold word;omega))
  refine ⟨bound,?_⟩
  obtain ⟨tp,rp,cp,data,h0,f0,keep⟩ := before (D:=D) (s:=x.volume K z)
    labels cur (by omega) fit
  have first : Held (x.task.matrix.shift K) (x.initial,seed) (Relocate.view x.base (start mem)) := by
    have a := Task.holding init mag
    refine ⟨fun q h => ?_,a.mag⟩
    rw [Relocate.view,start_same _ (by omega)]
    exact a.val q h
  have r : Host.Runway (panel b next) (ctx b W U) x x.base (x.volume K z) D g.need :=
    ⟨⟨by omega,room,hw⟩,hl,hk.trans_eq fix.symm,need.trans_eq fix.symm,
      fix.le.trans ((Nat.le_add_right ..).trans hs),
      degree (by unfold word;omega),fun _ _ h => stable h⟩
  obtain ⟨total,time⟩ := pass_bound grid hb pop len cheap
  have cap := (credit growth total grid).trans (degree (by unfold word;omega))
  obtain ⟨u,t,rr,c,⟨held,holes⟩,_,pr⟩ :=
    g.run r fix.le data h0 (fun i => f0 (x.base+i))
      hs (Task.space grid hb pop len _) (x.initial,seed) first cap
  obtain ⟨v,rf,cf,ff⟩ := moves_run (D:=D) Task.restore (by
    intro a h
    simp only [Task.restore,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega) (rr.safe f0)
  obtain ⟨fixed,hrest⟩ := after pr keep
  refine ⟨_,_,rp.seq (rr.seq rf),?_,?_,⟨fixed,hrest,?_⟩,ff⟩
  · change t ≤ Host.writeTime (consumed next x b) (fee x.task.J.n g.need) at c
    simp only [Task.restore,List.length_cons,List.length_nil] at cf
    have hmul := Nat.mul_le_mul_left (565+32*(fee x.task.J.n g.need+17)) time
    unfold ticks Host.writeTime at *
    omega
  · apply Task.displayed (u:=x.initial + x.cost * available next x b)
    refine ⟨fun q h => ?_,held.mag⟩
    rw [Relocate.view,restored _ (by omega)]
    exact held.val q h
  · intro j hj he
    rw [restored _ (by omega),Nat.add_assoc,holes _ hj he,start_same _ (by omega)]

end Sheet
end Word3.Probe.Link.Launch
