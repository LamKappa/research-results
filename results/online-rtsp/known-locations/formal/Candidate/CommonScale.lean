import Candidate.ControllerGate
import Candidate.Reduction
namespace OnlineRTSP.Controller
open Network Geo Dilation
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

variable {b : Nat} {m : MapData n} {plan : Plan b}

theorem Point.strong (p : 0<m.price) (a : Point plan (shrink m p) u) (z : ZeroWork m.data) :
    BoundEach m.data (policyAt plan m p) u := by
  intro r ok e
  exact Rat.le_trans (a.1.scales_back p z e ok).2
    (original_bound m.data r (one_pos p) p (ratio_inverse p) u
      (a.2 _ (valid_time (one_pos p) ok) e))

theorem mean_units (w : Rat) (f : Seed b → Rat) :
    mean (fun e => w*f e)=w*mean f := by
  unfold mean
  rw [sum_left,Rat.div_def,Rat.div_def,Rat.mul_assoc]

theorem Average.strong (p : 0<m.price) (a : Average plan (shrink m p) u) (z : ZeroWork m.data) :
    BoundMean m.data (policyAt plan m p) u := by
  intro r ok
  apply Rat.le_trans (mean_mono (f:=spent m.data (policyAt plan m p) r)
    (g:=fun e => m.price*(plan (shrink m p) e (changeClock (1/m.price) r)).1)
    (fun e => (a.1.scales_back p z e ok).2))
  rw [mean_units]
  exact original_bound m.data r (one_pos p) p (ratio_inverse p) u
    (a.2 _ (valid_time (one_pos p) ok))

theorem empty (ok : m.Correct J) (z : ZeroWork m.data) (plan : Plan b)
    (p : ¬0<m.price) (v : 213/100≤u) :
    SoundOn m.data (decideAt plan m) ∧ BoundEach m.data (decideAt plan m) u := by
  have x := m.price_nonneg
  have w := MapData.wait_ok ok z (.inl (by grind))
  rw [decideAt,dite_eq_right p]
  refine ⟨⟨fun _ => Drive.known m.wait_known,fun _ r _ => (w r).1⟩,?_⟩
  intro r _ _
  exact Rat.le_trans (w r).2 (Rat.mul_le_mul_of_nonneg_right v (OPT_nonnegative ..))

theorem core_point {p : Plan 0} (enough : 77*epochs≤J)
    (cert : ∀ {n} (m : MapData n), UnitInput m J → Point p m (219/100)) :
    CoreD (program J p) := by
  intro n d size st z
  let m := make d J
  have h := MapData.constructed d enough
  by_cases a : 0<m.price
  · have q := cert _ (fit h a st z size)
    change SoundOn m.data (decideAt p m) ∧ BoundEach m.data (decideAt p m) (219/100)
    rw [decideAt,dite_eq_left a]
    exact ⟨q.1.safe a z,q.strong a z⟩
  · exact empty h z p a (by decide +kernel : (213/100:Rat)≤219/100)

theorem core_average {p : Plan 256} (enough : 77*epochs≤J)
    (cert : ∀ {n} (m : MapData n), UnitInput m J → Average p m (213/100)) :
    CoreR (program J p) := by
  intro n d size st z
  let m := make d J
  have h := MapData.constructed d enough
  by_cases a : 0<m.price
  · have q := cert _ (fit h a st z size)
    change SoundOn m.data (decideAt p m) ∧ BoundMean m.data (decideAt p m) (213/100)
    rw [decideAt,dite_eq_left a]
    exact ⟨q.1.safe a z,q.strong a z⟩
  · have w := empty h z p a Rat.le_refl
    exact ⟨w.1,each_mean w.2⟩

end OnlineRTSP.Controller

