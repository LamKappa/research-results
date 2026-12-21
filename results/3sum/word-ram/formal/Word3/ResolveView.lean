import Word3.ResolvePacked
import Word3.ColumnResult
import Word3.Given
import Word3.RankMarked
import Word3.InventoryRead

/-! The exact carry-local data shared with the deployed ranker, the
    seven dictionary banks, and the terminal column consumer. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace Word3.Resolve
open Ram Probe.Axes
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

def Mask (u : Prepare.Data T w) := Carry.Pattern (Scale.internal κ u.n)

def View (T : Routes.Kit κ p m k) (w : ℕ) :=
  (u : Prepare.Data T w) × Mask u × ℕ

namespace View
variable (v : View T w)
abbrev u : Prepare.Data T w := v.1
abbrev q : Carry.Pattern (Scale.internal κ v.u.n) := v.2.1
abbrev out : ℕ := v.2.2
abbrev inst := v.u.inst
abbrev n := v.u.n
abbrev d := Scale.internal κ v.n
abbrev b (_v : View T w) := Scale.base κ
abbrev off := v.n^κ
abbrev J := Setup.job v.u v.q
abbrev h := highRows p m v.u.copies
abbrev l := lowRows p m v.u.copies
abbrev t := tailRows p m v.u.copies
abbrev low := v.l + v.t
abbrev size := v.inst.c * p^v.h

def plan : Rank.Plan p (v.d+1) v.h v.low :=
  Rank.selectedPlan p v.inst v.b v.off rankOrder v.h v.l v.t
    (reports T.block v.u.copies v.inst v.b v.off) v.q

def tags : Tags p v.h v.low :=
  Seed.tag T v.inst (Scale.outer m k v.n) v.b v.off v.q

def result (j : Fin v.inst.c) := part v.inst v.b v.off v.q j v.tags

def castPlan (P : Rank.Plan p (v.d+1) v.h v.low) : Rank.Plan p v.J.dim v.J.h (v.J.l+v.J.t) := by
  simp only [J,Rank.Deploy.Job.dim,Setup.job]
  exact P

abbrev deployed := v.castPlan v.plan

def available (r : Store) :=
  v.J.Labels v.J.l v.J.t v.deployed (Relocate.view (Setup.ranks v.u) r) ∧
  v.J.Marked v.deployed (Relocate.view (Setup.ranks v.u) r) ∧
  Columns.Decoded T v.inst v.n v.q v.out r

theorem from_rank {r old : Store}
    (h : v.J.Delivered v.deployed old (Relocate.view (Setup.ranks v.u) r))
    (hc : Columns.Decoded T v.inst v.n v.q v.out r) :
    v.available r := ⟨h.labels,h.flags,hc⟩

theorem sound (j : Fin v.inst.c) : Sound v.inst j (v.result j) := by
  have ok := Scale.size_ok T.cfg v.u.large v.u.ok
  exact part_sound v.u.ok (Nat.zero_lt_of_lt ok.base) ok.big _ _ _

end View
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {V : X → View T w}

structure Reads (C : Context X) (V : X → View T w) : Prop where
  live : Embeds C (Setup.live T w) (fun x => (V x).u)
  carry : NatFast C (fun x => Columns.carryWord (V x).q)
  out : NatFast C (fun x => (V x).out)
  area : ∀ {x D r}, C.ready x D r → (V x).out + 2*(V x).size ≤ D.words
  ready : ∀ {x D r}, C.ready x D r → (V x).available r

namespace Reads
variable (r : Reads C V)
theorem pull (r : Reads C V) (e : Embeds E C π) : Reads E (fun y => V (π y)) :=
  ⟨r.live.chain e,e.nat (u:=fun x => Columns.carryWord (V x).q) r.carry,
    e.nat (u:=fun x => (V x).out) r.out,fun h => r.area (e.ready h),
    fun h => r.ready (e.ready h)⟩

include r

theorem eq (x : X) : C.n x = (V x).n := r.live.n x

theorem source : Embeds C (Setup.source T w) (fun x => (V x).u) :=
  (Setup.back T w).chain r.live

theorem banks : Embeds C (Setup.memory T w) (fun x => (V x).u) :=
  (Setup.dictionaries T w).chain r.live

theorem raw : Raw C (fun x => (V x).inst) κ w := (Setup.raw T w).pull r.source

theorem n : NatFast C (fun x => (V x).n) := r.source.nat (Setup.raw T w).size

theorem digits : Width C (fun x => (V x).d) := (Setup.raw T w).internal.pull r.source

theorem copies : Width C (fun x => (V x).u.copies) :=
  (((Width.outer T.cfg (Setup.raw T w).size).left k).pull r.source)

theorem high : Width C (fun x => (V x).h) := r.copies.left (Scale.prefixRows p m)
theorem middle : Width C (fun x => (V x).l) := r.copies.left (Scale.bandRows p m)
theorem tail : Width C (fun x => (V x).t) := r.copies.left (Scale.tailRows p m)
theorem low : Width C (fun x => (V x).low) := r.middle.add r.tail

theorem size : NatFast C (fun x => (V x).size) := r.raw.target.mul (r.high.capacity p)

end Reads
end Word3.Resolve
