import BOne.SelectorRates
import BOne.ChooseGrid

/-! Tie the actual instruction selector to the batched mathematical
selection. The indicator-weighted emitter is the remaining instruction
subprogram. The zero auxiliary test is fully implemented. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
namespace BOne.Physical.Task
open Word3 Word3.Ram Word3.Rank Word3.Rank.Deploy Seven
variable {p m k B κ g q : ℕ} [hp : Fact p.Prime]
local notation "Batch" => Task p m k B κ g q
local notation "Project" => job (p:=p) (m:=m) (k:=k) (B:=B) (κ:=κ) (g:=g) (q:=q)

variable (T : BOne.Physical.Task p m k B κ g q)
abbrev blank : Returns Unit p T.job.dim T.job.ell := Size.empty p T.d T.c
abbrev final : Word3.Rank.Plan p T.job.dim T.job.h (T.job.l+T.job.t) := selectedPlan p T.x B (T.n^κ) k T.job.h T.job.l T.job.t (Size.empty p T.d) T.c
def code (p k B κ K : ℕ) [Fact p.Prime] (emit : Code) :=
  Job.selector p k B κ K emit zeroProbe.code zeroProbe.code

abbrev Paid (src : Store) (w K : ℕ) (emit : Code) (time : ℕ) : Prop :=
  T.job.Weighted src (T.x.tape T.n) (inputWords T.n) (T.z^span) w K emit time T.blank

structure Effects (src out : Store) (w : ℕ) : Prop where
  state : T.job.State T.job.l T.job.t T.final out
  delivered : T.job.Delivered T.final src out
  safe : Ram.Fits w out
  achieved : T.job.D.cert T.final k = 0
  all : ∀ R : Size.Engine p m T.s, Size.Exact R →
    Preview.colorRows T.job.D R k (Size.rest m T.s) le_rfl = T.final

theorem select {src : Store} {w K time : ℕ} {emit : Code}
    (reg : T.Ready K w) (given : T.job.Given src) (safe : Ram.Fits w src)
    (calls : T.Paid src w K emit time) :
    ∃ out t, Run (T.x.tape T.n) (inputWords T.n) (T.z^span) w
      (code p k B κ K emit) src out t ∧ t ≤ T.job.fullPrice time 16 16 ∧
      T.Effects src out w := by
  have e : T.blank.total = 0 := by simp [blank,Size.empty,Returns.total]
  have f : T.blank.Valid := Size.valid_empty _
  have z : 0 < T.z^span := Nat.pow_pos (Nat.zero_lt_of_lt T.positive)
  have u : 8^T.job.t * T.blank.total ≤ 0 := by rw [e,mul_zero]
  obtain ⟨out,t,h,c,a,d,s,_⟩ := Job.selector_run T.valid reg.fit reg.area.flags reg.capacity
    f u given safe calls (no_probe T.job (S:=T.blank) rfl z)
  refine ⟨out,t,h,c,a,d,s,T.ready.zero T.c,?_⟩
  intro R hr
  have h0 : Preview.Small T.job.D m T.s k := ⟨T.ready.buckets T.c⟩
  exact Preview.color_eq T.job.D R hr T.ready.pos h0 T.blank rfl _ le_rfl

theorem uniform {e : Batch → ℕ} {emit : Code} {K : ℕ}
    (he : Clock (Job.count Project) (amount steps) e) :
    ∃ d u, ∀ (T : Batch) (w : ℕ) (src : Store), u ≤ T.n → (T.n+2)^d ≤ w →
      T.job.Given src → Ram.Fits w src → T.Paid src w K emit (e T) →
      ∃ out t, Run (T.x.tape T.n) (inputWords T.n) (T.z^span) w
        (code p k B κ K emit) src out t ∧ t ≤ T.z^(steps+2) ∧ T.Effects src out w := by
  obtain ⟨d,n₀,hd⟩ := ready_for (p:=p) (m:=m) (k:=k) (B:=B) (κ:=κ) (g:=g) (q:=q) K
  obtain ⟨i,hi⟩ := clock he
  refine ⟨d,max n₀ ((2*Size.logCost i)^unit),?_⟩
  intro T w src hn hw given safe calls
  have reg := hd T w ((le_max_left ..).trans hn) hw
  obtain ⟨out,t,h,c,r⟩ := T.select reg given safe calls
  exact ⟨out,t,h,T.absorb steps i ((le_max_right ..).trans hn) (c.trans (hi T)),r⟩

end BOne.Physical.Task
