import RP.SF165.Rate.Subdivision

/-! Initial cover by six kinds: two ordinary intervals and a singleton,
four triangles for each priority interval and two priority cap segments. -/
namespace R65.Rate
open Cfg

def line (a b : Point) : Patch := tri a b b
def rectangle (a b c d : ℚ) (upper : Bool) : Patch :=
  tri ⟨a,c⟩ (if upper then ⟨a,d⟩ else ⟨b,c⟩) ⟨b,d⟩

def halfLow (lo : Bool) : ℚ := if lo then 0 else 1/2
def halfHigh (lo : Bool) : ℚ := if lo then 1/2 else 1
def lowF (f : ℚ) := decide (f ≤ 1/2)
def region (k : Kind) (lo top : Bool) : Patch :=
  if k.pr then
    if k.cap then line ⟨R,halfLow lo⟩ ⟨R,halfHigh lo⟩
    else rectangle k.lo k.hi (halfLow lo) (halfHigh lo) top
  else line ⟨k.lo,1⟩ ⟨k.hi,1⟩

def locate (a b x : ℚ) := (x-a)/(b-a)
def posS (k : Kind) (s : ℚ) := locate k.lo k.hi s
def posF (f : ℚ) := locate (halfLow (lowF f)) (halfHigh (lowF f)) f
def upperF (k : Kind) (s f : ℚ) := decide (posS k s ≤ posF f)
def lineW (x : ℚ) : W3 := ⟨1-x,x,0⟩
def startW (k : Kind) (s f : ℚ) : W3 :=
  if k.pr then
    if k.cap then lineW (posF f) else unitW (posS k s) (posF f)
  else lineW (posS k s)

theorem locate_ok {a b x : ℚ} (h : a ≤ x) (h' : x ≤ b) :
    0 ≤ locate a b x ∧ locate a b x ≤ 1 ∧ (1-locate a b x)*a+locate a b x*b=x := by
  rcases (h.trans h').eq_or_lt with rfl|hu
  · have hx := le_antisymm h h'
    subst x
    simp [locate]
  have he : 0 < b-a := sub_pos.mpr hu
  refine ⟨div_nonneg (sub_nonneg.mpr h) he.le,(div_le_one he).mpr (sub_le_sub h' le_rfl),?_⟩
  have ht : locate a b x * (b-a) = x-a := div_mul_cancel₀ _ he.ne'
  linarith only [ht]

theorem lineW_ok {x : ℚ} (hx : 0 ≤ x) (hy : x ≤ 1) : (lineW x).Good :=
  ⟨sub_nonneg.mpr hy,hx,le_rfl,by simp [lineW]⟩

theorem rectangle_eq (a b c d x y : ℚ) :
    Point.avg (unitW x y) (rectangle a b c d (decide (x ≤ y))) =
    ⟨(1-x)*a+x*b,(1-y)*c+y*d⟩ := by
  by_cases h : x ≤ y <;>
    simp only [rectangle,unitW,Point.avg,W3.avg,tri_zero,tri_one,tri_two,h,
      decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true] <;>
    congr 1 <;> ring

theorem half_ok {f : ℚ} (h : 0 ≤ f) (h' : f ≤ 1) :
    halfLow (lowF f) ≤ f ∧ f ≤ halfHigh (lowF f) := by
  unfold lowF
  by_cases t : f ≤ 1/2
  · rw [decide_eq_true t]
    exact ⟨h,t⟩
  rw [decide_eq_false t]
  exact ⟨(lt_of_not_ge t).le,h'⟩

theorem chart_ok {k : Kind} {s f : ℚ} (h : Valid k s f) :
    (startW k s f).Good ∧
      Point.avg (startW k s f) (region k (lowF f) (upperF k s f)) = ⟨s,f⟩ := by
  obtain ⟨hs,ht,hf,hg,he⟩ := h
  obtain ⟨hu,hv,hw⟩ := locate_ok hs ht
  obtain ⟨ha,hb⟩ := half_ok hf hg
  obtain ⟨hx,hy,hz⟩ := locate_ok ha hb
  change (1-posF f)*halfLow (lowF f)+posF f*halfHigh (lowF f) = f at hz
  change (1-posS k s)*k.lo+posS k s*k.hi = s at hw
  by_cases pr : k.pr = true
  · by_cases hc : k.cap = true
    · have eq : k = .capPri := by cases k <;> first | rfl | contradiction
      subst k
      have sr : R = s := le_antisymm hs ht
      simp only [startW,region,pr,hc,ite_true]
      refine ⟨lineW_ok hx hy,?_⟩
      simp only [Point.avg,W3.avg,lineW,line,tri_zero,tri_one,tri_two,zero_mul,add_zero,hz]
      congr 1
      linarith only [sr]
    simp only [startW,region,pr,hc,ite_true,Bool.false_eq_true,ite_false]
    refine ⟨(unit_ok hu hv hx hy).1,?_⟩
    rw [upperF,rectangle_eq,hw,hz]
  simp only [startW,region,pr,Bool.false_eq_true,ite_false]
  refine ⟨lineW_ok hu hv,?_⟩
  have eq := he (Bool.eq_false_iff.mpr pr)
  simp only [Point.avg,W3.avg,lineW,line,tri_zero,tri_one,tri_two,zero_mul,add_zero,hw,mul_one]
  congr 1
  linarith only [eq]

structure Atlas where
  chart : (k : Kind) → (lo top : Bool) → Checked k (region k lo top)

def Atlas.lookup (A : Atlas) (k : Kind) (s f : ℚ) : Enclosure :=
  (A.chart k (lowF f) (upperF k s f)).tree.atWeight (startW k s f)

theorem Atlas.located (A : Atlas) {k : Kind} {s f : ℚ} (h : Valid k s f) :
    (A.lookup k s f).weight.Good ∧ ∃ p,
      (A.lookup k s f).cell.OK k p ∧ Point.avg (A.lookup k s f).weight p = ⟨s,f⟩ := by
  obtain ⟨hw,he⟩ := chart_ok h
  obtain ⟨hm,p,hp,hv⟩ := Tree.atWeight_ok (A.chart k (lowF f) (upperF k s f)).valid hw
  exact ⟨hm,p,hp,hv.trans he⟩

end R65.Rate
