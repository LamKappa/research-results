import BOne.MainValues

/- Adapted from Word3/MainWeights.lean in W1 for the B1 integer design. -/

/-! The two weight arrays are regenerated for every monomial. Their
spans depend on actual list lengths, with no distinctness requirement. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 460000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable {j : Turn T w N K}
variable {a : Index T w N K}

def leftAt (a : Index T w N K) := weight (data a)
def rightAt (a : Index T w N K) := leftAt a + lsize a

theorem arrays (a : Index T w N K) : rightAt a + rsize a ≤ place 4 (parent a) := by
  have d : Setup.ranks (data a)+launch (data a) ≤ output (parent a) :=
    Nat.add_le_add_left (Nat.le_add_right ..) _
  exact (locations (data a)).trans
    (d.trans ((Nat.le_add_right ..).trans (site_fit (parent a))))

theorem slots {B n : Index T w N K → ℕ}
    (lo : ∀ a, leftAt a ≤ B a)
    (hi : ∀ a, B a + n a ≤ place 4 (parent a)) :
    Fill.Free (stage T w N K) B n := by
  constructor
  · intro a D s h
    exact ⟨(front_weight (parent a)).trans (lo a),
      (hi a).trans ((before_end _ 4 (by decide)).trans (stage_active h).good.enter.room)⟩
  · intro a D s y r e
    apply stage_keep r
    exact fun i h => e i ((shield_out h).imp
      (fun lt => lt.trans_le (lo a)) (fun ge => (hi a).trans ge))

theorem cover {B n : Index T w N K → ℕ}
    (lo : leftAt a ≤ B a) (hi : B a + n a ≤ place 4 (parent a))
    (h : Fill.Frame (stage T w N K) B n a s y) : Shield (parent a) s y := by
  intro i l
  exact h i (l.imp_right And.left)
    ((shield_out l).imp (fun lt => lt.trans_le lo) (fun ge => hi.trans ge))

theorem leftEnd (a : Index T w N K) : leftAt a + lsize a ≤ place 4 (parent a) :=
  (Nat.le_add_right (rightAt a) _).trans (arrays a)

theorem firstDone (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Does (stage T w N K) lsize (Fill.Done (stage T w N K) leftAt ldata) := by
  have r := input_read T w N K
  exact Fill.start (slots (fun _ => le_rfl) leftEnd)
    (r.nat (ptr_read T w 1)) (r.nat (Setup.raw T w).left) (left_local T w N K)

theorem lastDone (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Does (stage T w N K) rsize (Fill.Done (stage T w N K) rightAt rdata) := by
  have r := input_read T w N K
  exact Fill.start (slots (fun _ => Nat.le_add_right ..) arrays)
    ((r.nat (ptr_read T w 1)).add (r.nat (Setup.raw T w).left))
    (r.nat (Setup.raw T w).right) (right_local T w N K)

structure Weights (a : Index T w N K) (s : Store) : Prop where
  left : Fill.Installed s (leftAt a) (ldata a)
  right : Fill.Installed s (rightAt a) (rdata a)

def Weighted : Goal (Index T w N K) :=
  fun a D s y => (stage T w N K).ready a D y ∧ Shield (parent a) s y ∧ Weights a y

theorem fill (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Does (stage T w N K) (fun a => lsize a+rsize a) Weighted := by
  refine (firstDone T w N K).seq (lastDone T w N K) (fun _ => rfl) (fun _ => rfl)
    (fun _ r => r.1) ?_
  intro a D s u y _ h l
  have first := cover le_rfl (leftEnd a) h.2.1
  have second := cover (Nat.le_add_right ..) (arrays a) l.2.1
  refine ⟨l.1,first.trans second,?_,l.2.2⟩
  intro i
  have e := Nat.add_lt_add_left i.isLt (leftAt a)
  exact (l.2.1 _ (.inr ((front_weight (parent a)).trans (Nat.le_add_right ..)))
    (.inl e)).trans (h.2.2 i)

end BOne.Main
