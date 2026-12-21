import Word3.MainScreen
import Word3.RoundRun
import Word3.Subcall

/-! One physical carry. The numerical cutoffs are fixed at program
construction, uniformly for all lists and all carry patterns. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}

structure Input (T : Routes.Kit κ p m k) (w N K : ℕ) where
  x : Prepare.Data T w
  big : N ≤ x.n
  small : K ≤ x.n
  core : Setup.tail x ≤ unit x
  cols : colWords x ≤ unit x
  scratch : 20 ≤ Setup.front x

def Turn (T : Routes.Kit κ p m k) (w N K : ℕ) :=
  (u : Input T w N K) × Mask u.x

abbrev Turn.x (j : Turn T w N K) := j.1.x
abbrev Turn.q (j : Turn T w N K) : Mask j.x := j.2

theorem front (x : Prepare.Data T w) : Setup.front x ≤ Setup.ranks x :=
  (Setup.bank_low x 7).trans (Setup.bank_le x)

theorem pos (x : Prepare.Data T w) : Setup.ranks x + unit x = weight x := by
  rw [weight,ptr,Nat.one_mul]

variable {j : Turn T w N K}

structure Enter (j : Turn T w N K) (D : Device) (s : Store) : Prop where
  live : (Setup.live T w).ready j.x D s
  room : volume j.x ≤ D.words
  carry : s 18 = Columns.carryWord j.q
  one : s 19 = 1

theorem Enter.stable (r : Enter j D s) (h : Keep s y 20 (Setup.front j.x)) :
    Enter j D y :=
  ⟨(Setup.live T w).stable r.live (h.expand (by decide : 18 ≤ 20) le_rfl),r.room,
    (h _ (.inl (by decide : 18<20))).trans r.carry,
    (h _ (.inl (by decide : 19<20))).trans r.one⟩

def start (T : Routes.Kit κ p m k) (w N K : ℕ) : Context (Turn T w N K) where
  n j := j.x.n
  first := 20
  fence j := Setup.front j.x
  ready := Enter
  stable := Enter.stable

theorem back (T : Routes.Kit κ p m k) (w N K : ℕ) :
    Embeds (start T w N K) (Setup.live T w) (fun j => j.x) :=
  ⟨fun _ => rfl,(by decide : 18 ≤ 20),fun _ => rfl,fun h => h.live⟩

theorem getCarry (T : Routes.Kit κ p m k) (w N K : ℕ) :
    NatFast (start T w N K) (fun j => Columns.carryWord j.q) := by
  refine NatFast.reg (start T w N K) 18 (by decide : 18 < 20) (fun h => h.carry) ⟨2,?_⟩
  intro j
  have h : Columns.carryWord j.q < 2^Scale.internal κ j.x.n :=
    (Numbering.patterns _ j.q).isLt
  exact h.le.trans ((carry_bound j.x).trans
    ((Nat.le_self_pow (by decide : arena ≠ 0) _).trans (word j.x)))

theorem phase (T : Routes.Kit κ p m k) (w N K : ℕ) :
    Setup.Round (start T w N K) (fun j => j.x) (fun j => j.q) := by
  refine ⟨back T w N K,?_,?_⟩
  · simp_rw [← Columns.carryWord_eq]
    exact getCarry T w N K
  · intro j D s y r h
    have first := j.1.scratch.trans ((front j.x).trans (Setup.header_low j.x 3))
    have port : Setup.Ports j.x D s := r.live.1
    have e : ∀ a < 20, y a = s a := fun a ha => h a (by unfold Setup.gap;omega)
    exact ⟨⟨⟨port.tape,port.length,port.space,(e _ (by decide)).trans port.arg⟩,
      Setup.common_keep j.x r.live.2 h⟩,r.room,(e _ (by decide)).trans r.carry,
      (e _ (by decide)).trans r.one⟩

theorem unit_read (T : Routes.Kit κ p m k) (w : ℕ) :
    NatFast (Setup.source T w) unit :=
  ((Width.outer T.cfg (Setup.raw T w).size).capacity (Scale.unit m k)).pow arena

theorem ptr_read (T : Routes.Kit κ p m k) (w i : ℕ) :
    NatFast (Setup.source T w) (fun x => ptr x i) :=
  (Setup.ranks_read T w).add ((NatFast.const _ i).mul (unit_read T w))

theorem origin_read (T : Routes.Kit κ p m k) (w K : ℕ) :
    NatFast (Setup.source T w) (fun x => origin x K) :=
  (Setup.ranks_read T w).add ((((unit_read T w).add
    ((NatFast.const _ 2).mul (Setup.raw T w).size)).add
    (NatFast.const _ 1)).add (NatFast.const _ K))

end Word3.Main
