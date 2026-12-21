import Word3.PanelPlan

/-! From an unaggregated two-word record per original input position,
compute the exact merged answers at their separate addresses. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Panel
open Stream.Rates ReadTable Orbit Probe Probe.Axes Grouped Finset
open scoped Classical
variable {p m k v e d j : ℕ} [Fact p.Prime]
open Ram
variable {κ B n w f : ℕ} {T : Routes.Kit κ p m k} {D : Device} {mem : Store}

omit [Fact p.Prime] in
theorem frame_card (cfg : Scale.Settings κ p m k) (hn : Scale.cutoff κ m k ≤ n)
    (hj : j ≤ bitsPer p m (k*Scale.outer m k n)) :
    Fintype.card (Binary j) ≤ (n+2)^2 := by
  rw [binary_card]
  exact (Nat.pow_le_pow_right (by decide) hj).trans
    ((grid_of_settings cfg hn).ell_pow.trans (Scale.fits_square (Scale.large_fit cfg hn) (by decide)))

theorem Engine.run (E : Engine T) {x : Instance} (L : Layer p m k v d e)
    (fa fb : ℤ → ℤ) (r : Delta p m k v) (g : Direct p d) (τ : Origin d)
    (hj : j ≤ ell p d) (s : Binary (ell p d-j)) (F : Binary j → flat k v → FKey p m)
    (hx : Admissible x n κ f)
    (ha : L.left ⊆ keys x.A) (hb : L.right ⊆ keys x.B)
    (hf : ∀ z ∈ L.left, (fa z).natAbs ≤ (n+2)^w)
    (hg : ∀ z ∈ L.right, (fb z).natAbs ≤ (n+2)^w)
    (hv : Scale.Fits (Scale.unit m k) n (Scale.root m k v)) (he : e ≤ Scale.tail p m k v)
    (hc : Fintype.card (Binary j) ≤ (n+2)^2)
    (hs : E.Prepared v e B mem F (packet x L fa fb r g τ hj s))
    (space : Relocate.Area D B (E.capacity v e + 2*(x.a+x.b)))
    (wide : (n+2)^E.degree w ≤ D.limit) (fit : Fits D.limit mem) :
    Achieves D E.code mem (E.ticks v e (x.a+x.b)) fun y =>
      y 0 = B ∧ Fits D.limit y ∧
      (∀ h z q t, y (B+address E.alpha h z q t) = signalAt T L fa fb r g τ hj s F h z q t) ∧
      ∀ i ≥ 9, i < B ∨ B+E.capacity v e ≤ i → y i = mem i := by
  let u := packet x L fa fb r g τ hj s
  have mass : x.a+x.b ≤ (n+2)^2 := by
    have h := Nat.mul_le_mul_right (n+2) (show 2 ≤ n+2 by omega)
    rw [pow_two];have := hx.lengthA;have := hx.lengthB;omega
  have ar (z : Fin (x.a+x.b)) :
      E.addresses F u.rows z.val = recordAddr E.alpha F (u.rows z) := by
    simp [Engine.addresses,z.isLt]
  have hw := packet_size x L fa fb r g τ hj s hf hg
  obtain ⟨_,_,hr⟩ := records_run (dev:=D) T.toStock E.alpha E.core E.checks F
    u.rows (E.addresses F u.rows) u.weight ar hv he hc mass hw hs.depth hs.tail hs.size
    hs.count hs.items space wide hs.base fit
  apply hr.imp
  rintro y ⟨hbase,hfit,hread,_,frame⟩
  refine ⟨hbase,hfit,?_,frame⟩
  have left := packet_left x L fa fb r g τ hj s ha
  have right := packet_right x L fa fb r g τ hj s (by have := T.cfg.psize;omega) hb
  dsimp only at left right
  unfold u at hread
  rw [left,right] at hread
  exact hread

end Word3.Panel
