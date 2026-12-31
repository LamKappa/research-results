import BOne.FindPreserve

/- Adapted from Word3/ResolveMounted.lean in W1 for the B1 integer design. -/

/-! The interface for a descending carry tour. Register 17 stores the
base, 18 holds the current ordinal, and 19 belongs to the caller.
The decoded output and the permanent preparation precede W. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

structure Mounted (v : View T w) (W R : ℕ) (D : Device) (r : Store) : Prop where
  ports : Setup.Ports v.u D r
  common : Setup.common v.u r
  ordinal : r 18 = (Columns.carryWord v.q : ℤ)
  decoded : v.available r
  preserved : Setup.tail v.u ≤ W
  start : Setup.front v.u ≤ v.out
  endAt : v.out+2*v.size ≤ W
  space : need v.u R ≤ D.words

namespace Mounted
variable {v : View T w} {W R : ℕ} {D : Device} {r y : Store}

theorem control (s : Mounted v W R D r) : 20 ≤ W := by
  have hh := (Setup.bank_le v.u).trans ((Setup.ranks_le v.u).trans
    ((Setup.coeff_le v.u).trans s.preserved))
  unfold Setup.bank Setup.pitch at hh
  omega

theorem move (s : Mounted v W R D r) (h : y 17 = r 17) (k : y 18 = r 18)
    (e : ∀ i, Setup.front v.u ≤ i → i < W → y i = r i) : Mounted v W R D y := by
  have hs : ∀ i, Setup.front v.u ≤ i → i < Setup.tail v.u → y i = r i :=
    fun i hi ht => e i hi (ht.trans_le s.preserved)
  exact ⟨⟨s.ports.tape,s.ports.length,s.ports.space,h.trans s.ports.arg⟩,
    Setup.core_ready T w s.common (fun i l r => hs i l (r.trans_le ((Setup.limit_place _).trans (Setup.coeff_le _)))),k.trans s.ordinal,
    v.available_move s.decoded hs (fun i hl hr => e _ (s.start.trans hl) (hr.trans_le s.endAt)),
    s.preserved,s.start,s.endAt,s.space⟩

end Mounted

variable {X : Type} {V : X → View T w} {W R : X → ℕ}

def mounted (V : X → View T w) (W R : X → ℕ) : Context X where
  n x := (V x).n
  first := 20
  fence x := Setup.front (V x).u
  ready x := Mounted (V x) (W x) (R x)
  stable := fun h e => h.move (e _ (.inl (by decide))) (e _ (.inl (by decide)))
    (fun _ hi _ => e _ (.inr hi))

theorem mounted_live :
    Embeds (mounted V W R) (Setup.live T w) (fun x => (V x).u) :=
  ⟨fun _ => rfl,(by decide : 18 ≤ 20),fun _ => rfl,fun h => ⟨h.ports,h.common⟩⟩

theorem mounted_source :
    Embeds (mounted V W R) (Setup.source T w) (fun x => (V x).u) :=
  (Setup.back T w).chain mounted_live

theorem mounted_carry :
    NatFast (mounted V W R) (fun x => Columns.carryWord (V x).q) := by
  have e := mounted_source (V:=V) (W:=W) (R:=R)
  have q := ((Setup.raw T w).insideBOne.pull e).capacity 2
  apply NatFast.reg (mounted V W R) 18 (by decide : 18<20) (fun h => h.ordinal)
  exact q.word.of_le fun x => (V x).ordinal.isLt.le

theorem mounted_reads (out : NatFast (mounted V W R) (fun x => (V x).out))
    (gap : ∀ x, stop (W x) (V x).n ≤ R x) : Reads (mounted V W R) V := by
  refine ⟨mounted_live,mounted_carry,out,?_,fun h => h.decoded⟩
  intro x D r h
  have lo : W x ≤ R x := by
    have := gap x
    rw [stop_eq] at this
    exact (Nat.le_add_right ..).trans this
  have hi : R x ≤ need (V x).u (R x) :=
    (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  exact h.endAt.trans (lo.trans (hi.trans h.space))

end BOne.Resolve
