import Word3.RankSelectionFit
import Word3.LinkIndicator
import Word3.LinkJournal

/-! Choose the address exponent before compiling the two probes and
the indicator-weighted kernel. Their code and the wrapping selector
are fixed across all large inputs and all carry patterns. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2300
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Word3.Setup.Selection
open Ram Probe.Axes Rank.Deploy Probe.Link
variable {κ p m k g W : ℕ} [hp : Fact p.Prime] {T : Routes.Kit κ p m k}

def program (L : Launch.Library T W) : Code :=
  Job.selector p rankOrder (Scale.base κ) κ L.K L.body
    (Launch.Task.wrap L.warm.code) (Launch.Task.wrap L.probe.code)

def price (L : Launch.Library T W) (x : Prepare.Data T g)
    (q : Carry.Pattern (Scale.internal κ x.n)) :=
  (job x q).fullPrice (L.duration x) ((L.init x).price 0) (L.price x)

private theorem increase_price {n z e : ℕ} (a b : ℕ) (hz : 0 < z) (hab : a ≤ b) :
    charge n (z^a) e ≤ charge n (z^b) e := by
  have h := Nat.pow_le_pow_right hz hab
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)

theorem cost (L : Launch.Library T W) (g : ℕ) :
    ∃ e, ∀ (x : Prepare.Data T g) q, price L x q ≤ charge x.n (x.z^29369650) e := by
  let F := task (T:=T) (g:=g)
  let V := amount (T:=T) (g:=g) 29369640
  have R : Job.Rates F V := rates T g 29369640 (by decide)
  have a : Clock (Job.count F) V (fun u => L.duration u.1) :=
    ⟨L.exponent,fun u => L.emit_time u.1⟩
  have b : Clock (Job.count F) V (fun u => (L.init u.1).price 0) :=
    ⟨L.exponent,fun u => L.start_time u.1⟩
  have c : Clock (Job.count F) V (fun u => L.price u.1) :=
    ⟨L.exponent,fun u => L.check_time u.1⟩
  obtain ⟨e,h⟩ := R.total a b c
  refine ⟨e,fun x q => ?_⟩
  have result := h ⟨x,q⟩
  dsimp only [Job.count,F,task,V,amount] at result
  exact result.trans (increase_price 29369640 29369650 x.grid.pos (by decide))

def final (x : Prepare.Data T g) (q : Carry.Pattern (Scale.internal κ x.n)) :=
  let J := job x q
  J.D.finish rankOrder J.h J.l (Launch.journal x q) J.t

structure Result (x : Prepare.Data T g) (q : Carry.Pattern (Scale.internal κ x.n))
    (w : ℕ) (mem out : Store) : Prop where
  fit : (job x q).Fits (x.z^26606000) w
  state : (job x q).State (job x q).l (job x q).t (final x q).1 out
  delivered : (job x q).Delivered (final x q).1 mem out
  safe : Ram.Fits w out
  ac : (job x q).D.AC (final x q).1 x.n rankOrder
  valid : (final x q).2.Valid
  total : (final x q).2.total*p^(job x q).t ≤ 8^(job x q).t*(Launch.journal x q).total

theorem Result.stored {x : Prepare.Data T g} {q : Carry.Pattern (Scale.internal κ x.n)}
    {w : ℕ} {mem out : Store} (h : Result x q w mem out)
    (input : Launch.Stored x q mem) : Launch.Stored x q out :=
  input.move h.delivered.kept

end Word3.Setup.Selection
