import ST.Unit

/-! The scalar part of the rebate rule. No topology, order of
transactions, upper bound on the height or choice of tariffs here. -/
namespace ST.Deal

inductive Field where
  | p | q | l | l' | r | r' | z | x | x' | u | u' | tax
  deriving DecidableEq, Repr

abbrev Book := Field → ℝ

noncomputable section
def alpha (v : Book) : ℝ := v .p/2 + v .q
def g (v : Book) := v .l' - v .l
def gr (v : Book) := v .r' - v .r
def slip (v : Book) := (v .p-v .q)/2 + v .l' - v .z
def M (v : Book) := alpha v + v .r' - v .x'
def N (v : Book) := alpha v + v .l' - v .u'
def alt (v : Book) := g v + v .r' - v .u'
def M0 (v : Book) := alpha v + v .r' - v .x
def N0 (v : Book) := alpha v + v .l' - v .u
def back (v : Book) := v .u - alpha v - v .l
def turn (v : Book) := v .r' - alpha v - v .l

def low (d : ℕ) (v : Book) : ℝ :=
  min ((g v - v .tax) / d)
    (min ((slip v - v .tax) / ((d:ℝ)+1))
      (min ((M v - v .tax) / d)
        (min ((N v + gr v - v .tax) / d)
          ((max (N v) (alt v) - v .tax) / d))))

def f (d : ℕ) (v : Book) : ℝ := max 0 (low d v)
def amount (d : ℕ) (v : Book) : ℝ := ((d:ℝ)+1)*f d v + v .tax
def payC (d : ℕ) (v : Book) : ℝ := max 0 (min (amount d v) (N0 v + f d v))
def payA (d : ℕ) (v : Book) : ℝ := amount d v - payC d v

structure Sound (v : Book) : Prop where
  ga : 0 ≤ g v
  gb : 0 ≤ gr v
  xm : v .x ≤ v .x'
  um : v .u ≤ v .u'
  tax : 0 ≤ v .tax
  a : 0 ≤ alpha v
  l : 0 ≤ v .l

variable {d : ℕ} {v w : Book}

theorem f_nn (d v) : 0 ≤ f d v := le_max_left ..
theorem amount_nn (s : Sound v) (d) : 0 ≤ amount d v :=
  add_nonneg (mul_nonneg (by positivity) (f_nn ..)) s.tax
theorem payC_nn (d v) : 0 ≤ payC d v := le_max_left ..
theorem payC_le (s : Sound v) (d) : payC d v ≤ amount d v :=
  max_le (amount_nn s d) (min_le_left ..)
theorem payA_nn (s : Sound v) (d) : 0 ≤ payA d v := sub_nonneg.mpr (payC_le s d)
theorem allocation (d v) : payA d v + payC d v = amount d v := sub_add_cancel .. 

theorem lower (hd : 0 < d) {x : ℝ} : x ≤ low d v ↔
    d*x + v .tax ≤ g v ∧
    ((d:ℝ)+1)*x + v .tax ≤ slip v ∧
    d*x + v .tax ≤ M v ∧
    d*x + v .tax ≤ N v + gr v ∧
    d*x + v .tax ≤ max (N v) (alt v) := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  simp only [low,le_min_iff, le_div_iff₀ p, le_div_iff₀ (show (0:ℝ)<d+1 by positivity),
    le_sub_iff_add_le,mul_comm x]

theorem f_eq {d v} (h : 0 < f d v) : f d v = low d v :=
  max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le

structure Live (d : ℕ) (v : Book) : Prop extends Sound v where
  pos : 0 < f d v
  lo : amount d v - f d v ≤ g v
  sl : amount d v ≤ slip v
  ml : amount d v - f d v ≤ M v
  nr : amount d v - f d v ≤ N v + gr v
  nu : amount d v - f d v ≤ max (N v) (alt v)

theorem Sound.live (s : Sound v) (hd : 0<d) (p : 0 < f d v) : Live d v := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := (lower hd).mp (f_eq p).le
  exact ⟨s,p,by unfold amount;linarith, h2, by unfold amount;linarith,
    by unfold amount;linarith,by unfold amount;linarith⟩

theorem Sound.f_bound (s : Sound v) (hd : 0<d) : d*f d v ≤ g v := by
  rcases (f_nn d v).eq_or_lt with h | h
  · rw [←h,mul_zero];exact s.ga
  have t := (s.live hd h).lo
  unfold amount at t
  linarith [s.tax]

theorem Sound.f_small (s : Sound v) (hd : 0<d) : f d v ≤ g v := by
  have u : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact (le_mul_of_one_le_left (f_nn ..) u).trans (s.f_bound hd)

theorem Live.swap (a : Live d v) (p : 0 < payC d v) :
    payC d v - f d v ≤ M0 v ∧ payC d v - f d v ≤ N0 v := by
  constructor
  · have t : M v ≤ M0 v := by unfold M M0;linarith [a.xm]
    linarith [a.ml,payC_le a.toSound d]
  · have z : payC d v = min (amount d v) (N0 v + f d v) :=
      max_eq_right ((lt_max_iff.mp p).resolve_left (lt_irrefl _)).le
    rw [z]
    linarith [min_le_right (amount d v) (N0 v + f d v)]

theorem Live.more (a : Live d v) (p : 0 < payA d v) :
    N v ≤ N0 v ∧ N0 v < amount d v - f d v ∧ payA d v ≤ amount d v - f d v - N0 v := by
  have k : N v ≤ N0 v := by unfold N N0;linarith [a.um]
  have u : min (amount d v) (N0 v + f d v) ≤ payC d v := le_max_right ..
  have e : N0 v + f d v < amount d v := by
    by_contra! h
    rw [min_eq_left h] at u
    linarith [allocation d v]
  rw [min_eq_right e.le] at u
  exact ⟨k,by linarith,by linarith [allocation d v]⟩

theorem Live.double_right (a : Live d v) : payA d v - f d v ≤ gr v := by
  rcases (payA_nn a.toSound d).eq_or_lt with h|h
  · rw [←h];linarith [a.pos,a.gb]
  obtain ⟨le,_,lt⟩ := a.more h
  linarith [a.nr,a.pos]

theorem Live.pivot (a : Live d v) (p : 0 < payA d v) :
    payA d v ≤ back v ∧ payA d v ≤ turn v ∧ 0 < v .u := by
  obtain ⟨le,lt,ha⟩ := a.more p
  have q : amount d v - f d v ≤ alt v :=
    (le_max_iff.mp a.nu).resolve_left (not_le.mpr (le.trans_lt lt))
  have L : payA d v ≤ back v := by
    unfold back
    have z := a.lo
    unfold g at z
    unfold N0 at ha
    linarith
  refine ⟨L,?_,?_⟩
  · unfold turn
    unfold N0 at ha
    unfold alt g at q
    linarith [a.um]
  unfold back at L
  linarith [a.a,a.l]

structure Improves (d : ℕ) (v w : Book) (t : ℝ) : Prop where
  nn : 0 ≤ t
  ga : g v - v .tax ≤ g w - w .tax + d*t
  sl : slip v - v .tax ≤ slip w - w .tax + d*t
  ml : M v - v .tax ≤ M w - w .tax + d*t
  nr : N v + gr v - v .tax ≤ N w + gr w - w .tax + d*t
  n : N v - v .tax ≤ N w - w .tax + d*t
  alt : alt v - v .tax ≤ alt w - w .tax + d*t

theorem Improves.loss {t} (h : Improves d v w t) (hd : 0<d) :
    f d v - f d w ≤ t := by
  rcases (f_nn d v).eq_or_lt with p|p
  · rw [←p];linarith [f_nn d w,h.nn]
  obtain ⟨a,b,c,e,u⟩ := (lower hd).mp (f_eq p).le
  have ne : f d v - t ≤ low d w := by
    apply (lower hd).mpr
    refine ⟨by linarith [h.ga],by linarith [h.sl,h.nn],by linarith [h.ml],by linarith [h.nr],?_⟩
    rcases le_max_iff.mp u with z|z
    · exact le_max_of_le_left (by linarith [h.n])
    exact le_max_of_le_right (by linarith [h.alt])
  linarith [show low d w ≤ f d w from le_max_right ..]
end
end ST.Deal
