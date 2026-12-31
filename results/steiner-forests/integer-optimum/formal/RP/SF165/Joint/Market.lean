import RP.SF165.Rate.Strategy
import RP.SF167.MinimumClosure

namespace R65.Smooth
noncomputable section
open R67 R67.Closure Finset Rate
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] [QCode X]
  {i j : X} {k : Index}

/-- The public quote has no access to a block of the optimum or a
role assignment. Arcs include implications from missing rows. -/
structure Market (X : Type) where
  arc : X → X → Prop
  y : X → ℚ
  pr : X → Bool
  s : X → ℚ
  f : X → ℚ
  miss : X → Bool

def Market.OK (m : Market X) := (∀ i, m.arc i i) ∧ (∀ i,0 ≤ m.y i) ∧
  (∀ i,Valid (classify (m.pr i) (m.s i)) (m.s i) (m.f i))

abbrev Key (X : Type) := X × Bool
abbrev Response (X : Type) := X → Index → ℚ
def Market.chain (m : Market X) (x z : Key X) : Prop :=
  x.2 = false ∧ z.2 = true ∧ m.arc x.1 z.1
def Market.mass (m : Market X) (x : Key X) := m.y x.1
def Market.act (m : Market X) (A : Atlas) (i : X) := A.action (m.pr i) (m.s i) (m.f i) (m.miss i)

def mean (z : Response X) (i : X) (b : Index → ℚ) := ∑ j,z i j*b j
def Convex (z : Response X) := ∀ i, (∀ j,0 ≤ z i j) ∧ ∑ j,z i j = 1

namespace Market
variable (m : Market X) (A : Atlas) (z : Response X)
def mix (i : X) (b : Action → ℚ) := mean z i (fun j => b (m.act A i j))
def leftD (i : X) := m.mix A z i (fun a => a.N - a.K)
def rightD (i : X) := m.mix A z i (fun a => a.D - a.N)
def deviation (x : Key X) := if x.2 then m.rightD A z x.1 else m.leftD A z x.1
def backing := ∑ i, m.y i * m.mix A z i (fun a => a.D)
def voteCost (v : Key X → ℚ) (i : X) :=
  m.mix A z i (fun a => v (i,false)*a.K + (1-v (i,true))*a.D + (v (i,true)-v (i,false))*a.N)

variable {m A z}
omit [DecidableEq X] [Fintype X] [QCode X] in
theorem bound (hm : m.OK) (A : Atlas) (i : X) (k : Index) :
    let a := m.act A i k
    (-5) ≤ a.K ∧ a.K ≤ 5 ∧ -5 ≤ a.D ∧ a.D ≤ 5 ∧ -5 ≤ a.N ∧ a.N ≤ 5 :=
  (A.action_bounds (hm.2.2 i) k (miss:=m.miss i)).2.2.2.2.2.2

omit [DecidableEq X] [Fintype X] [QCode X] in
theorem weigh (hz : Convex z) (i : X) (b : Index → ℚ)
    {l u : ℚ} (h : ∀ j,l ≤ b j ∧ b j ≤ u) :
    l ≤ mean z i b ∧ mean z i b ≤ u := by
  have hs (x : ℚ) : (∑ j,z i j*x) = x := by rw [← sum_mul,(hz i).2,one_mul]
  exact ⟨(hs l).symm.trans_le (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h j).1 ((hz i).1 _)),
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j).2 ((hz i).1 _)).trans_eq (hs u)⟩

omit [DecidableEq X] [Fintype X] [QCode X] in
theorem deviation_bound (hm : m.OK) (A : Atlas) (hz : Convex z) (x : Key X) :
    -10 ≤ m.deviation A z x ∧ m.deviation A z x ≤ 10 := by
  unfold deviation
  split
  · apply weigh hz
    intro k
    obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := bound hm A x.1 k
    constructor <;> linarith
  · apply weigh hz
    intro k
    obtain ⟨h₁,h₂,_,_,h₃,h₄⟩ := bound hm A x.1 k
    constructor <;> linarith

omit [DecidableEq X] [Fintype X] [QCode X] in
theorem difference (m : Market X) (A : Atlas) (z : Response X) (v : Key X → ℚ) (i : X) :
    m.voteCost A z v i = m.mix A z i (fun a => a.D) -
      (m.leftD A z i * v (i,false) + m.rightD A z i * v (i,true)) := by
  unfold voteCost leftD rightD mix mean
  rw [sum_mul,sum_mul,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Market
end
end R65.Smooth
