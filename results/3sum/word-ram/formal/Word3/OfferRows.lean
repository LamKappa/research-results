import Word3.OfferKeys

/-! The record tape has one slot per source position. Repeated positions
other than the first contribute zero. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Panel
open Stream.Rates ReadTable Orbit Probe Probe.Axes Grouped Finset
open scoped Classical
variable {p m k v e d j : ℕ} [Fact p.Prime]

abbrev Layer (p m k v d e : ℕ) :=
  Lanes ℤ (Direct p d) (Axes.Full p (25*m) (k*v)) (BandAll p (25*m) (k*v)) (Tail p e)

variable (x : Instance) (L : Layer p m k v d e) (fa fb : ℤ → ℤ) (r : Delta p m k v)
    (g : Direct p d) (τ : Origin d) (hj : j ≤ ell p d) (s : Binary (ell p d-j))

def packet : Dual x.a x.b (LeftKey p m k v e) (UnshiftedKey p m k v e (Binary j)) where
  left i := lhs r (L.x (x.A i))
  right i := rhs r g hj (L.y (x.B i))
  f := signal x.A L.left (fun u => if (L.x u).1.1=g then fa u else 0)
  g := signal x.B L.right (fun u => if sent g τ hj s (L.y u).1.1 then fb u else 0)

theorem packet_left (ha : L.left ⊆ keys x.A) :
    let u := packet x L fa fb r g τ hj s
    leftOf u.rows u.weight = Post.leftBank (Probe.mass L.left L.x fa g) r := by
  intro u
  funext h a b w
  rw [Dual.left_at]
  change (∑ i, if lhs r (L.x (x.A i)) = (h,a,b,w) then
      signal x.A L.left (fun z => if (L.x z).1.1=g then fa z else 0) i else 0) = _
  rw [signal_sum x.A ha (fun z => lhs r (L.x z))]
  unfold Post.leftBank Probe.mass
  apply sum_congr rfl
  intro z _
  generalize L.x z = y
  rcases y with ⟨⟨t,f⟩,q,u⟩
  simp only [lhs_iff,←ite_and,Prod.mk.injEq]
  apply if_congr _ rfl rfl
  tauto

theorem packet_right (hp : 4 < p) (hb : L.right ⊆ keys x.B) :
    let u := packet x L fa fb r g τ hj s
    rightOf u.rows u.weight = (fun l t =>
      Post.rightBank (rightTable L.right L.y fb g τ hj s t) r l) := by
  intro u
  funext l t b w
  rw [Dual.right_at]
  change (∑ i, if rhs r g hj (L.y (x.B i)) = (l,t,b,w) then
      signal x.B L.right (fun z => if sent g τ hj s (L.y z).1.1 then fb z else 0) i else 0) = _
  rw [signal_sum x.B hb (fun z => rhs r g hj (L.y z))]
  unfold Post.rightBank
  rw [one_right hp]
  apply sum_congr rfl
  intro z _
  simp only [rhs_iff,←ite_and]
  apply if_congr _ rfl rfl
  tauto

theorem packet_size {W : ℕ}
    (ha : ∀ z ∈ L.left, (fa z).natAbs ≤ W) (hb : ∀ z ∈ L.right, (fb z).natAbs ≤ W) :
    ∀ i < x.a+x.b, ((packet x L fa fb r g τ hj s).weight i).natAbs ≤ W := by
  apply Dual.bound
  · intro i
    simp only [packet,signal]
    split
    · rename_i h
      split
      · exact ha _ h.2
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · intro i
    simp only [packet,signal]
    split
    · rename_i h
      split
      · exact hb _ h.2
      · exact Nat.zero_le _
    · exact Nat.zero_le _

end Word3.Panel
