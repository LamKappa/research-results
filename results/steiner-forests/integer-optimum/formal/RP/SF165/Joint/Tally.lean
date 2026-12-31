import RP.SF165.Joint.Market
import RP.SF167.TimeSelect
import RP.SF165.Joint.Regret

namespace R65.Smooth
noncomputable section
open R67 R67.Closure Finset Rate
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] [QCode X]
  {i j : X} {k : Index}

namespace Market
variable {m : Market X} {A : Atlas} {z : Response X} {w : Key X → ℚ}
    {B : Finset (Key X)}

def belief (m : Market X) := scan m.chain m.mass
def answer (m : Market X) (w : Key X → ℚ) (i : X) : Index → ℚ :=
  prob (m.belief w (i,false)) (m.belief w (i,true))
def stepD (m : Market X) (A : Atlas) (w : Key X → ℚ) := m.deviation A (m.answer w)
def book (m : Market X) (A : Atlas) : ℕ → Key X → ℚ
  | 0 => fun _ => 0
  | j+1 => let u := book m A j
           fun x => u x + m.stepD A u x
def daily (m : Market X) (A : Atlas) (j : ℕ) : Response X :=
  m.answer (m.book A j)
def reply (m : Market X) (A : Atlas) : Response X :=
  fun i k => avg length fun j => m.daily A j i k

theorem probabilities (hm : m.OK) (w : Key X → ℚ) (i : X) :
    0 ≤ m.belief w (i,false) ∧ m.belief w (i,false) ≤ m.belief w (i,true) ∧
    m.belief w (i,true) ≤ 1 :=
  ⟨(scan_bounds ..).1,scan_arc (show m.chain (i,false) (i,true) from ⟨rfl,rfl,hm.1 i⟩),
    (scan_bounds ..).2⟩

theorem related (he : m.arc i j) (w : Key X → ℚ) :
    m.belief w (i,false) ≤ m.belief w (j,true) :=
  scan_arc (show m.chain (i,false) (j,true) from ⟨rfl,rfl,he⟩)

theorem admissible (hm : m.OK) (w : Key X → ℚ) : Convex (m.answer w) := by
  intro i
  obtain ⟨hp,hpq,hq⟩ := probabilities hm w i
  exact prob_dist hp hpq hq

theorem legal (hm : m.OK) (A : Atlas) : Convex (m.reply A) := by
  intro i
  constructor
  · intro k
    exact (const_avg length_pos 0).symm.trans_le (avg_le
      fun j _ => (admissible hm (m.book A j) i).1 k)
  · unfold reply
    rw [← avg_sum (F:=univ) (fun j k => m.daily A j i k)]
    have h : ∀ j, (∑ k,m.daily A j i k) = 1 := fun j => (admissible hm (m.book A j) i).2
    simp only [h,const_avg length_pos]

theorem path (hm : m.OK) (A : Atlas) :
    Path (m.book A) (fun j => m.stepD A (m.book A j)) :=
  ⟨rfl,fun _ => rfl,fun _ x => deviation_bound hm A (admissible hm _) x⟩

omit [DecidableEq X] [QCode X] in
theorem weight (m : Market X) : total m.mass = 2*total m.y := by
  unfold total
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,mass,mass,two_mul]

theorem daily_bound (hm : m.OK) (A : Atlas) (w : Key X → ℚ) (i : X) :
    -Cfg.σ ≤ m.voteCost A (m.answer w) (m.belief w) i := by
  obtain ⟨hp,hpq,hq⟩ := probabilities hm w i
  exact A.action_posterior (hm.2.2 i) (m.miss i) hp hpq hq

end Market
end
end R65.Smooth
