import RP.SF167.JointGroups
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

namespace Season.Scene
open Parcel Docket Sweep
variable [tune : Precision]
    {a : Scene g P F h Y T} {cfg : Setup} {Q : Partition V} {X : Finset (Mask D)}

def settings (_ : Unit := ()) := parameters seats (quotaFor seats)
omit tune in
theorem explicit (n : ℕ) :
    n ≤ (parameters n (quotaFor n)).n ∧
    room (parameters n (quotaFor n)) ∧ (parameters n (quotaFor n)).C.lamp.M=rangePrice :=
  ⟨le_rfl,le_rfl,rfl⟩

omit tune in
theorem admissible : Usable settings := explicit seats

omit tune in
theorem fixed_seats {n : ℕ} (hn : n < visits) : seatsAt (indexAt n) ≤ seats :=
  (maximum_bound seatsAt hn).trans (Nat.le_succ _)

theorem fits_tier {n : ℕ} (hn : n < visits) (he : baseRank = horizonAt (indexAt n))
    (hh : Usable cfg) : space cfg := by
  have h₀ : 25*threshold rounds = seatsAt (indexAt n) := by
    unfold seatsAt threshold rounds
    rw [he,Nat.mul_assoc]
  exact ⟨h₀.le.trans ((fixed_seats hn).trans hh.1),hh.2⟩

omit tune in
theorem any_size {n : ℕ} (hn : 10≤n) {P : Prop}
    (f : ∀ [p : Precision], @baseRank p = n → P) : P :=
  @f ⟨n,hn⟩ rfl

end Season.Scene
end
end R67.Era
