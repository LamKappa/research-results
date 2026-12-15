import Evidence.ControlBase
import Evidence.Rate

namespace MinPlus.Charged
open RealT4
noncomputable section

/-- Ordinary words and addresses pay a full quadratic word fee, even
at wide-register steps. The price includes the output pointer traversal. -/
def base : Control.Engine := fun u X Y Q =>
  let z := IntegerAP.run u X Y Q
  ⟨z.data,z.cost * (AP.wordBits u)^2⟩

def Afee (n u : ℕ) := 10^11 * n * slack (4*n)^5 * (u+1)^4

theorem Afee_mono (n u v : ℕ) (h : u ≤ v) : Afee n u ≤ Afee n v :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

/-- Lemma 3 for arbitrary prescribed lists, even with signed weights. -/
theorem prescribed {u : ℕ} {X : List AP.Left} {Y : List AP.Right} {Q : List AP.Ask}
    (h : AP.RawOK u 1 X Y Q) :
    let z := base u X Y Q
    z.val = Q.map (fun t => AP.rawAnswer X Y t 0) ∧
    z.cost ≤ 10^10 * (1+X.length+Y.length+Q.length*slack Q.length^5) * (u+1)^4 := by
  refine ⟨IntegerAP.solve_eq h,?_⟩
  let m := 1+X.length+Y.length+Q.length*slack Q.length^5
  have hq : Q.length ≤ Q.length*slack Q.length^5 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (slack_pos _))
  have hm : AP.work X.length Y.length Q.length 1 = m := by
    unfold AP.work m; ring
  have hu : AP.wordBits u ≤ 30*(u+1) := by unfold AP.wordBits; omega
  have ht : IntegerAP.ticks u X Y Q ≤ 4000000*m*(u+1)^2 := by
    apply (IntegerAP.ticks_le h).trans
    have hr : m ≤ m*(u+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    have hx : 1+X.length+Y.length+Q.length ≤ m := by unfold m; omega
    unfold AP.footprint AP.mainBound
    rw [hm,Nat.mul_assoc 300000 m,Nat.mul_assoc 4000000 m]
    omega
  calc
    _ ≤ 4000000*m*(u+1)^2 * (30*(u+1))^2 := Nat.mul_le_mul ht (Nat.pow_le_pow_left hu 2)
    _ = 3600000000 * (m*(u+1)^4) := by ring
    _ ≤ 10^10 * (m*(u+1)^4) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by unfold m; ring

theorem A_contract : Control.Contract base Afee := by
  intro f P Z C hf hs s h
  have hn : 1 ≤ f.n := Nat.mul_pos f.np f.bp
  refine ⟨rfl,IntegerAP.priced (Frame.legal hf hs s h) hn ?_ ?_ ?_⟩
  · simp [Frame.lefts,Frame.n]
  · simp only [Frame.rights,grid_len,Frame.n]; exact le_of_eq (by ring)
  · simp only [Frame.requests,List.length_map,List.length_range]; omega

end
end MinPlus.Charged
