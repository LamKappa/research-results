import BOne.PackedMemory

/-! A single code tree constructs the three dense directories in order.
Time is bounded by six primary-grid sweeps with polynomial bit overhead.
The following kernel may reuse all scratch, but all three directories
will be live simultaneously. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
namespace BOne.Window.Board
open Word3 Word3.Ram
variable {κ p m k w U cut : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}
local notation "C" => ctx T w U cut
local notation "V" => Board T w U cut

def finishAt (i : ℕ) (b : V) (D : Device) (_ y : Store) := Filled i b D y
def wave (s : Side) (b : V) := b.r.bins + s.count b.r

theorem add_side (s : Side) :
    Does (state T w U cut s.number) (wave s) (finishAt (s.number+1)) := by
  have e := back (T:=T) (w:=w) (U:=U) (cut:=cut) s.number
  apply (s.fill e (e.nat (bank_fast s)) (free s)).imp
  intro b D z y _ a
  refine ⟨a.1.enter,?_⟩
  intro t ht
  by_cases q : t = s
  · subst t;exact a.2.2
  have h : t.number < s.number := by
    have one : t.number ≠ s.number := by
      intro h
      apply q
      cases t <;> cases s <;> first | rfl | simp [Side.number] at h
    omega
  exact a.1.contents t h

def work (b : V) := wave Side.lhs b + wave Side.rhs b + wave Side.dst b
theorem install : Does C work (finishAt 3) := by
  have a : Does C (wave Side.lhs) (finishAt 1) := by
    refine (add_side (T:=T) (w:=w) (U:=U) (cut:=cut) Side.lhs).extend
      (π:=id) ⟨fun _ => rfl,le_rfl,fun _ => rfl,?_⟩
    intro b D y h
    exact ⟨h,fun s hs => (Nat.not_lt_zero _ hs).elim⟩
  have b : Does C (fun x => wave Side.lhs x + wave Side.rhs x) (finishAt 2) :=
    a.seq (add_side Side.rhs) (fun _ => rfl) (fun _ => rfl) (fun _ h => h)
      (fun _ _ h => h)
  exact b.seq (add_side Side.dst) (fun _ => rfl) (fun _ => rfl) (fun _ h => h)
    (fun _ _ h => h)

theorem limit (b : V) : work b ≤ b.r.time := by
  have v : 6 ≤ b.r.z := (by decide : 6 ≤ 100000000).trans b.r.x.ready.size.zbig
  have h := b.r.size
  have a := (Side.lhs.count_le b.r).trans b.r.pay
  have f := (Side.rhs.count_le b.r).trans b.r.pay
  have c := (Side.dst.count_le b.r).trans b.r.pay
  have lo : work b ≤ 6*b.r.z^Seven.unit := by unfold work wave;omega
  apply lo.trans
  apply (Nat.mul_le_mul_right _ v).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt b.r.x.positive)
    (by decide : Seven.unit+1 ≤ Physical.Task.steps)

abbrev Grid (T : Setup.Rig κ p m k) (w U cut : ℕ) := state T w U cut 3
def After (T : Setup.Rig κ p m k) (w U cut : ℕ) : Prop :=
  Does (Grid T w U cut) bill Done

theorem prepend (h : After T w U cut) : Compiled T w U := by
  have j : Does C (fun b => work b + bill b) Done :=
    install.seq h (fun _ => rfl) (fun _ => rfl) (fun _ g => g) (fun _ _ g => g)
  obtain ⟨c,s,d,e,r⟩ := j
  refine ⟨cut,c,s,d,e+e+1,?_⟩
  intro b D m g
  obtain ⟨y,t,h0,ht,p⟩ := r g
  refine ⟨y,t,h0,?_,p⟩
  apply ht.trans
  apply le_trans _ (charge.plus (le_refl (charge b.r.n (bill b) e))
    (le_refl (charge b.r.n (bill b) e)))
  rw [charge,charge,←Nat.add_mul]
  apply Nat.mul_le_mul_right
  change work b + bill b + 1 ≤ bill b+1+(bill b+1)
  have hh : work b ≤ bill b := limit b
  omega

end BOne.Window.Board
