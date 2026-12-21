import Word3.RankSelectionData

/-! Uniform workspace and word budget before any weighted kernel runs.
The scale exponent absorbs all fixed polylogarithmic factors with a
threshold depending only on the implementation. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2300
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Word3.Setup.Selection
open Ram Probe.Axes Rank.Deploy
variable {κ p m k g : ℕ} [hp : Fact p.Prime] {T : Routes.Kit κ p m k}

private theorem widen (z a b : ℕ) (hz : 0 < z) (h : a ≤ b) : z^a ≤ z^b :=
  Nat.pow_le_pow_right hz h

private theorem absorb {u n z e : ℕ} (hf : Scale.Fits u n z)
    (hn : (2*Scale.factor e)^Scale.reserve ≤ n) :
    charge n (z^26604804) e ≤ z^26606000 := by
  have le := (Nat.pow_le_pow_iff_left (by decide : Scale.reserve ≠ 0)).mp (hn.trans hf.enough)
  have a : z^26604804 ≤ 1*z^26604804 := (one_mul _).symm.le
  have h := hf.charge a e
  have h' := h.trans (Nat.mul_le_mul_right (z^(26604804+1)) le)
  rw [←pow_succ'] at h'
  exact h'.trans (widen z (26604804+1+1) 26606000 (Nat.zero_lt_of_lt hf.positive) (by decide))

private theorem cubic {u n z : ℕ} (hf : Scale.Fits u n z) :
    z^35595218 ≤ (n+2)^3 := by
  have h := widen z 35595218 ((Scale.reserve-1)*3) (Nat.zero_lt_of_lt hf.positive) (by decide)
  rw [pow_mul z (Scale.reserve-1)] at h
  exact h.trans (Nat.pow_le_pow_left (hf.large.trans (Nat.le_add_right _ _)) _)

theorem storage (T : Routes.Kit κ p m k) (g : ℕ) :
    ∃ n₀, ∀ u : Case T g, n₀ ≤ u.1.n →
      (task u).envelope (amount 26604804 u) ≤ u.1.z^26606000 := by
  have R := rates T g 26604804 le_rfl
  obtain ⟨e,h⟩ := R.storage (fun u => u.1.matrix_linear)
  exact ⟨(2*Scale.factor e)^Scale.reserve,fun u hx => (h u).trans (absorb u.1.fitted hx)⟩

theorem width (T : Routes.Kit κ p m k) (g : ℕ) :
    ∃ d, ∀ u : Case T g, (task u).peak (u.1.z^35595218) ≤ (u.1.n+2)^d := by
  have R := rates T g 26604804 le_rfl
  have h : Bound (Job.count (task (T:=T) (g:=g))) (amount 26604804) :=
    ⟨2,fun u => Scale.fits_square u.1.fitted (by decide : 26604804 ≤ (Scale.reserve-1)*2)⟩
  have b : Bound (Job.count (task (T:=T) (g:=g))) (amount 35595218) :=
    ⟨3,fun u => cubic u.1.fitted⟩
  exact R.peak_bound h b (Rank.Raw.wordFactor p (Scale.base κ) κ (2*rankOrder)) (fun _ => rfl)

structure Size (x : Prepare.Data T g) (q : Carry.Pattern (Scale.internal κ x.n)) (K w : ℕ) :
    Prop where
  small : K ≤ x.n
  area : (job x q).Area K (x.z^26604804) (x.z^26606000)
  fit : (job x q).Widths (x.z^26606000) w (x.z^35595218)
  capacity : (job x q).Capacity (x.z^26606000) w K
    (K+(job x q).x.c*p^(job x q).h+x.z^26604804)

theorem size (T : Routes.Kit κ p m k) (g K : ℕ) :
    ∃ d n₀, ∀ (x : Prepare.Data T g) (q : Carry.Pattern (Scale.internal κ x.n)) (w : ℕ),
      n₀ ≤ x.n → (x.n+2)^d ≤ w → Size x q K w := by
  obtain ⟨n₀,h⟩ := storage T g
  obtain ⟨d,hd⟩ := width T g
  refine ⟨max d 2,max n₀ K,?_⟩
  intro x q w large word
  have hs := Scale.fits_square x.fitted (by decide : 26606000 ≤ (Scale.reserve-1)*2)
  have sw := hs.trans ((raised (size_two _) (le_max_right ..)).trans word)
  have hw := (hd ⟨x,q⟩).trans ((raised (size_two _) (le_max_left ..)).trans word)
  have small : K ≤ x.n := (le_max_right ..).trans large
  have large' : n₀ ≤ x.n := (le_max_left ..).trans large
  have a := Job.area (job_valid x q) small (h ⟨x,q⟩ large')
  dsimp only [amount] at a
  dsimp only [task] at hw
  exact ⟨small,a,Job.scheduled a sw hw,Job.capacity (job_valid x q) a sw hw⟩

end Word3.Setup.Selection
