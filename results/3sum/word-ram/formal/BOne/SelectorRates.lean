import BOne.Task
import Word3.RankSelectorWidths

/-! Numerical resources for the W1 selector specialized at the new
dimensions. The emitter's live workspace and its full call time are
separate parameters. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxRecDepth 6000
set_option maxHeartbeats 650000
namespace BOne.Physical.Task
open Word3 Word3.Ram Word3.Rank Word3.Rank.Deploy Seven
variable {p m k B κ g q i : ℕ} [hp : Fact p.Prime]
local notation "Batch" => Task p m k B κ g q
local notation "Project" => job (p:=p) (m:=m) (k:=k) (B:=B) (κ:=κ) (g:=g) (q:=q)

theorem rates (hi : memBits ≤ i) : Job.Rates Project (amount i) := by
  let N := Job.count Project
  have a : Tiny N (fun T : Batch => T.job.dim) :=
    LogCount.tiny ⟨κ+2,fun T => T.shortDim⟩
  have b : Tiny N (fun T : Batch => T.s) := ⟨1,fun T => by rw [pow_one];exact T.shortBlocks⟩
  have c (T : Batch) : T.z^memBits ≤ amount i T :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt T.positive) hi
  refine ⟨valid,a,(Tiny.const N (highBits*m)).mul b,(Tiny.const N (siteBits*m)).mul b,
    (Tiny.const N (siteBits*m)).mul b,
    fun T => T.cells.trans (c T),fun T => T.labels.trans (c T),?_⟩
  obtain ⟨d,h⟩ := Job.raw_clock p B κ (2*k) N
  refine ⟨d,fun T => (h T).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ 1))⟩
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.out.pos)).trans (T.cells.trans (c T))

abbrev reserved := memBits+4
abbrev span := reserved+2
abbrev steps := timeBits+5

theorem storage : ∃ n₀, ∀ T : Batch, n₀ ≤ T.n →
    T.job.envelope (T.z^reserved) ≤ T.z^span := by
  have R : Job.Rates Project (amount reserved) := rates (by decide)
  obtain ⟨e,h⟩ := R.storage (fun _ => Nat.zero_le _)
  exact ⟨(2*Size.logCost e)^unit,fun T hn => T.absorb reserved e hn (h T)⟩

theorem word : ∃ d, ∀ T : Batch, T.job.peak 0 ≤ (T.n+2)^d := by
  have R : Job.Rates Project (amount reserved) := rates (by decide)
  have a : Bound (Job.count Project) (amount reserved) :=
    ⟨2,fun T => T.square (by decide : reserved ≤ (unit-2)*2)⟩
  exact R.peak_bound a (Bound.const _ 0) (Raw.wordFactor p B κ (2*k)) (fun _ => rfl)

structure Ready (T : Batch) (K w : ℕ) : Prop where
  small : K ≤ T.n
  area : T.job.Area K (T.z^reserved) (T.z^span)
  fit : T.job.Widths (T.z^span) w 0
  capacity : T.job.Capacity (T.z^span) w K (K+T.x.c*p^T.job.h+T.z^reserved)

theorem ready_for (K : ℕ) : ∃ d n₀, ∀ (T : Batch) w,
    n₀ ≤ T.n → (T.n+2)^d ≤ w → T.Ready K w := by
  obtain ⟨n₀,h⟩ := storage (p:=p) (m:=m) (k:=k) (B:=B) (κ:=κ) (g:=g) (q:=q)
  obtain ⟨d,hd⟩ := word (p:=p) (m:=m) (k:=k) (B:=B) (κ:=κ) (g:=g) (q:=q)
  refine ⟨max d 2,max n₀ K,?_⟩
  intro T w hn hw
  have sw := (T.square (i:=span) (by decide)).trans
    ((raised (size_two _) (le_max_right ..)).trans hw)
  have peak := (hd T).trans ((raised (size_two _) (le_max_left ..)).trans hw)
  have e : K ≤ T.n := (le_max_right ..).trans hn
  have a := Job.area T.valid e (h T ((le_max_left ..).trans hn))
  exact ⟨e,a,Job.scheduled a sw peak,Job.capacity T.valid a sw peak⟩

theorem clock {e : Batch → ℕ} (he : Clock (Job.count Project) (amount steps) e) :
    Clock (Job.count Project) (amount steps) (fun T => T.job.fullPrice (e T) 16 16) := by
  have R : Job.Rates Project (amount steps) := rates (by decide)
  exact R.total he (Clock.const _ _ _) (Clock.const _ _ _)

end BOne.Physical.Task
