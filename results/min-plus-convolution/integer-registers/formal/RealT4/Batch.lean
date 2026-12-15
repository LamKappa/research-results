import RealT4.Frame

noncomputable section
namespace RealT4.AP
open RealT4.Machine

def indexAll : Code GroupIn (Machine.Tree ℤ) := .bind digitsP typedP
def save : Code Bundle Saved :=
  .bind (.seq toGroup indexAll) (.gate (.pair (.snd (.fst (.fst L))) (.pair (.snd L) R)))
def build : Code Local Saved :=
  .bind dimensionsP (.bind dirNext save)

def disk (u K D r : ℕ) (Q : List Ask) (Y : List Right) (X : List Left) :=
  indexed (depth u) (bag D K (Sphere.extra r) (bandX D r Q X) Y (bandQ D r Q))
def saved (u K D : ℕ) (Q : List Ask) (Y : List Right) (X : List Left) : Saved :=
  let r := Q.length/D
  (D,directory (depth u) r (names D Q),disk u K D r Q Y X)

def sizeCost (h b l q y x : ℕ) :=
  groupCost h b l q y x + (32+l*(85+h*160)) + 1

theorem size_linear (h b l q y x : ℕ) :
    sizeCost h b l q y x ≤ 2000*(l+q+y+x+1)*(h+b+2) := by
  have hv := groupCost_linear h b l q y x
  unfold sizeCost; nlinarith

def work (x y q K : ℕ) := x+y+K*q*slack q^5+1
theorem work_parts (x y q K : ℕ) (h : 0 < K) :
    x+y+q+1 ≤ work x y q K ∧ K*q*slack q^5 ≤ work x y q K := by
  have h₀ := Nat.le_mul_of_pos_left q h
  have h₁ := Nat.le_mul_of_pos_right (K*q) (Nat.pow_pos (slack_pos q) (n:=5))
  unfold work
  omega

def jobCost (u x y q K : ℕ) := 13000 * work x y q K * (depth u+2)
def buildCost (u x y q K : ℕ) := 18000 * work x y q K * (depth u+2)

variable {u K D r : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

theorem RawOK.job_budget (s : RawOK u K X Y Q) (g : Band D r Q) :
    sizeCost (depth u) (field u) (2*Sphere.extra r*D*K) (bandQ D r Q).length Y.length
       (bandX D r Q X).length ≤ jobCost u X.length Y.length Q.length K := by
  apply le_trans (size_linear _ _ _ _ _ _)
  have e := band_volume K Q g
  have f : 2*Q.length*K*slack Q.length^5 = 2*(K*Q.length*slack Q.length^5) := by ring
  rw [f] at e
  have hp := (work_parts X.length Y.length Q.length K s.kp).1
  have hq := q_length D r Q
  have hx := x_length D r Q X
  have ht := (show
      2*Sphere.extra r*D*K+(bandQ D r Q).length+Y.length+(bandX D r Q X).length+1 ≤
      3*work X.length Y.length Q.length K by unfold work at *; omega)
  have hs : depth u+field u+2 ≤ 2*(depth u+2) := by unfold depth field;omega
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2000 ht) hs)
  unfold jobCost
  nlinarith [Nat.zero_le (work X.length Y.length Q.length K * depth u)]

theorem RawOK.indexAll (s : RawOK u K X Y Q) (g : Band D r Q) {δ : ℝ} (hδ : 0 < δ) :
    Runs (cap u) AP.indexAll (prepared u K D r δ Q Y X) (disk u K D r Q Y X)
      (jobCost u X.length Y.length Q.length K) := by
  have t := s.ready g
  exact (Runs.bind (t.digits_runs hδ) (t.index_digits δ) le_rfl).relax (s.job_budget g)

theorem RawOK.save (s : RawOK u K X Y Q) (g : Band D r Q) {δ : ℝ} (hδ : 0 < δ) :
    Runs (cap u) AP.save (bundle u K D r δ Q Y X) (saved u K D Q Y X)
      (prepCost (depth u) Q.length X.length+jobCost u X.length Y.length Q.length K+25) := by
  have hr := Runs.seq (s.assemble g δ) (s.indexAll g hδ) le_rfl
  apply Runs.bind (y:=disk u K D r Q Y X)
    (a:=prepCost (depth u) Q.length X.length+jobCost u X.length Y.length Q.length K+1) (b:=22)
  · exact hr
  · refine .gate ?_ (by simp [Gate.safe]) (by decide)
    unfold saved
    rw [← g.rows];rfl
  · omega

private theorem cost_aux (u x y q k : ℕ) (hk : 0 < k) :
    (180+depth u*115) + ((32+dirCost (depth u) q) +
      (prepCost (depth u) q x+jobCost u x y q k+25)+1)+1 ≤ buildCost u x y q k := by
  have h := (work_parts x y q k hk).1
  have hp := Nat.mul_le_mul_right (depth u) h
  unfold dirCost prepCost jobCost convertCost buildCost
  nlinarith

theorem RawOK.build (s : RawOK u K X Y Q) (g : Band D r Q) {δ : ℝ} (hδ : 0 < δ) :
    Runs (cap u) AP.build (shared u K δ Q Y X,D) (saved u K D Q Y X)
      (buildCost u X.length Y.length Q.length K) := by
  exact (Runs.bind (s.dimensions_runs g δ)
    (Runs.bind (s.dir_runs g δ) (s.save g hδ) le_rfl) le_rfl).relax (cost_aux _ _ _ _ _ s.kp)

end RealT4.AP
