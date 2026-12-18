import RP.Next.Constants

/-! Rational constants and the price response for the timed SF orders. -/
namespace Relay

def r : ℚ := 8459/5000
def z : ℚ := 40481/50000
def p : ℚ := 49807/100000
def J := p*r
def k := 1-z*z
def W := 2*z*z-2*p
def C := 2*z*z-p
def ω : ℚ := 303/5000
def θ : ℚ := 9/50
def Q : ℚ := 3/20
def β := 1-θ-Q
def A : ℚ := 10841/50000
def L : ℚ := 23/1000
def h : ℚ := 1/20
def μ : ℚ := 111/1000
def V : ℚ := 117/1000
def μ₃ : ℚ := 1/250
def V₃ : ℚ := 23/250
def N : ℚ := 1/5
def η : ℚ := 3/10000
def ε : ℚ := 1/1000000000000

theorem Jpos : 0 < J := by norm_num [J,p,r]
theorem Jone : J ≤ 1 := by norm_num [J,p,r]
theorem kpos : 0 < k := by norm_num [k,z]
theorem ppos : 0 < p := by norm_num [p]
theorem hpos : 0 < h := by norm_num [h]
theorem Lpos : 0 < L := by norm_num [L]
theorem Apos : 0 < A := by norm_num [A]
theorem Wpos : 0 < W := by norm_num [W,z,p]
theorem Qpos : 0 < Q := by norm_num [Q]
theorem θpos : 0 < θ := by norm_num [θ]
theorem ωpos : 0 < ω := by norm_num [ω]
theorem βpos : 0 < β := by norm_num [β,θ,Q]
theorem paid : p+k < J := by norm_num [p,k,z,J,r]

structure Segment where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving Repr, DecidableEq

def Segment.atX (l : Segment) (x : ℚ) := l.b+(x-l.a)*(l.d-l.b)/(l.c-l.a)
def Segment.mixX (l : Segment) (t : ℚ) := (1-t)*l.a+t*l.c
def Segment.mixY (l : Segment) (t : ℚ) := (1-t)*l.b+t*l.d

def heights : List ℚ :=
  [23904,24433,24937,25417,25875,26313,26732,27133,27518,27888,28245,28587,
    28916,29232,29536,29828,30109,30380,30641,30893,31136,31370,31597].map
     (fun n : ℕ => (n:ℚ)/100000)

def ramp : List Segment :=
  (List.range 22).map (fun i =>
    ⟨1+(i:ℚ)/40, heights[i]?.getD 0, 1+((i:ℚ)+1)/40, heights[i+1]?.getD 0⟩) ++
  [⟨31/20,31597/100000,8/5,k⟩]

def low : Segment := ⟨0,A,1,A+L⟩
def plateau : Segment := ⟨8/5,k,2,k⟩
def slopes := low :: ramp
def segments := slopes ++ [plateau]

theorem Segment.mix_spec (l : Segment) (hs : l.a < l.c) (x : ℚ)
    (hl : l.a ≤ x) (hh : x ≤ l.c) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ l.mixX t = x ∧ l.mixY t = l.atX x := by
  have hca := sub_pos.mpr hs
  refine ⟨(x-l.a)/(l.c-l.a),div_nonneg (sub_nonneg.mpr hl) hca.le,
    (div_le_one hca).mpr (by linarith only [hh]), ?_,?_⟩
  · unfold mixX
    field_simp
    ring
  · unfold mixY atX
    field_simp
    ring

end Relay

