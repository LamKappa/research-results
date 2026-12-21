import Word3.ReadTable
import Word3.ProbeReceive
import Word3.ProbeReady

/-! The address resolver is a finite table selected before the input.
An arbitrarily long lookup performs one such fixed lookup per block.
No choice on a variable-size set of original input records is needed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
namespace Word3.Routes
open Wiring Orbit
variable {p k κ m a : ℕ} [Fact p.Prime]

structure Code (b : Fixed p k) where
  select : Request p k → Fin b.batches × Mark (Groups k) k
  ok : ∀ x, receiver p b (select x).1 x ∧ provider p b (select x).2 ∧
    decode p b (select x).1 (select x).2 = x

theorem enabled (b : Fixed p k) (h : Certified p b) : Nonempty (Code b) := by
  have ready (x : Request p k) :
      ∃ y : Fin b.batches × Mark (Groups k) k,
        receiver p b y.1 x ∧ provider p b y.2 ∧ decode p b y.1 y.2 = x := by
    obtain ⟨i,hi⟩ := (first_receiver p b h x).exists
    obtain ⟨z,hz⟩ := ((provider_iff p b i x).mp hi.1).exists
    exact ⟨(i,z),hi,hz⟩
  choose f hf using ready
  exact ⟨⟨f,hf⟩⟩

def ids {b : Fixed p k} (c : Code b) {I : Type} (x : I → Request p k) :=
  fun i => (c.select (x i)).1

def marks {b : Fixed p k} (c : Code b) {I : Type} (x : I → Request p k) :=
  fun i => (c.select (x i)).2

theorem valid {b : Fixed p k} (c : Code b) {I : Type} (x : I → Request p k) :
    Probe.At p b x (ids c x) (marks c x) := fun i => c.ok (x i)

structure Kit (κ p m a : ℕ) [Fact p.Prime] extends Scale.Stock κ p m a where
  route : Code block
  ready : Probe.Axes.Ready block

theorem for_prime (hp : 512 ≤ p) (hb : 4*Scale.base κ < p)
    (hκ : 0 < κ) (prices : Geom.AdmitsPrices ℚ) :
    ∃ m a, Nonempty (Kit κ p m a) := by
  have hp4 : 4 < p := by omega
  have he : 0 < Scale.epsilon := by unfold Scale.epsilon; norm_num
  obtain ⟨c,hc⟩ := Filter.eventually_atTop.mp
    ((Orbit.eventual_rates he hp4).and (Orbit.absorb_costs p he))
  let m := 1+c+Dims.loss p
  obtain ⟨⟨b,hv,hr⟩,hu,_,_⟩ := hc (25*m) (by unfold m;omega)
  have hmu : Scale.epsilon * Orbit.M (25*m) = m := by
    unfold Scale.epsilon Orbit.M
    push_cast
    ring
  rw [hmu,Real.rpow_natCast] at hu
  obtain ⟨L,a,ha,P,hP⟩ := Wiring.build prices hp4 b hv
  obtain ⟨D⟩ := Dims.digit_map p (25*m)
  obtain ⟨U⟩ := Banks.exists_prime_map p
  obtain ⟨f⟩ := enabled b hv
  have cfg : Scale.Settings κ p m a := ⟨hκ,hb,hp,by unfold m;omega,by unfold m;omega,ha⟩
  let T : Scale.Stock κ p m a := ⟨cfg,b,hv,hr,L,P,hP,D,U⟩
  exact ⟨m,a,⟨⟨T,f,⟨hv,T.batch_cost,hu⟩⟩⟩⟩

theorem prepare (hκ : 0 < κ) (prices : Geom.AdmitsPrices ℚ) :
    ∃ p, ∃ _ : Fact (Nat.Prime p), ∃ m a, Nonempty (Kit κ p m a) := by
  obtain ⟨p,hp,hb,hs⟩ := Scale.prime κ
  let hf : Fact (Nat.Prime p) := ⟨hp⟩
  exact ⟨p,hf,for_prime hs hb hκ prices⟩

end Word3.Routes
