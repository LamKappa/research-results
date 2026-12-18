import RP.Relay.Shape
namespace Relay

private theorem positiveSquare {c u l : ℚ} (hc : 0 < c) :
    0 ≤ c*u^2+l*u+l^2/(4*c) := by
  have h4 : 0 < 4*c := by positivity
  rw [← mul_nonneg_iff_of_pos_left h4]
  convert sq_nonneg (2*c*u+l) using 1
  field_simp
  ring

def funding (x r : ℚ) :=
  (2*A-k)*r + L*r*min r ((3-x)/2) +
    (2-x-r)*(μ-p*max 0 (h*min 3 (x+2*r)-V))

private theorem small (x y r : ℚ) (hx : x+2*r ≤ 3)
    (ha : 0 ≤ qa.eval x y) (hb : 0 ≤ qb.eval x y) :
    (k-y)*x ≤ funding x r := by
  unfold funding
  rw [min_eq_left (show r ≤ (3-x)/2 by linarith only [hx]),min_eq_right hx]
  rw [qa_eq] at ha
  rw [qb_eq] at hb
  rcases le_total (h*(x+2*r)-V) 0 with hn|hp
  · rw [max_eq_left hn]
    linarith only [ha,positiveSquare (u:=r) (l:=2*A-k-μ) Lpos]
  · rw [max_eq_right hp]
    have hc : 0 < c2 := by unfold c2; exact add_pos Lpos (mul_pos
      (mul_pos (by norm_num) ppos) hpos)
    have hq := positiveSquare (u:=r) (l:=2*A-k-(μ+p*V-p*h*x)-2*p*h*(2-x)) hc
    unfold c2 at hq hb
    linarith only [hb,hq]

private theorem reduce_funding (x r : ℚ) (hr : r ≤ 2-x) (ha : 3 ≤ x+2*r) :
    funding x ((3-x)/2) ≤ funding x r := by
  have hx : x ≤ 1 := by linarith only [hr,ha]
  have hq : (3-x)/2 ≤ r := by linarith only [ha]
  have eq : x+2*((3-x)/2)=3 := by ring
  unfold funding
  rw [eq,min_self,min_self,min_eq_right hq,min_eq_left ha,
    max_eq_right (show 0 ≤ h*3 - V by norm_num [h,V])]
  have hh : 0 ≤ (2*A-k)+L*((3-x)/2)-(μ-p*(h*3-V)) := by
    norm_num [A,k,z,L,μ,p,h,V]
    linarith
  linarith only [mul_nonneg hh (sub_nonneg.mpr hq)]

private theorem plain_funding {x r : ℚ} (hx : x ≤ 2)
    (hr : 0 ≤ r) (hs : r ≤ 2-x) : 0 ≤ funding x r := by
  have h0 : 0 ≤ 2*A-k := by norm_num [A,k,z]
  have h1 := mul_nonneg h0 hr
  have h2 := mul_nonneg (mul_nonneg Lpos.le hr) (le_min hr
     (show 0 ≤ (3-x)/2 by linarith only [hx]))
  have h3 : max 0 (h*min 3 (x+2*r)-V) ≤ h*3-V := by
    exact max_le (by norm_num [h,V])
      (by linarith only [mul_le_mul_of_nonneg_left (min_le_left (3:ℚ) (x+2*r)) hpos.le])
  have h4 := mul_le_mul_of_nonneg_left h3 ppos.le
  have h5 : p*(h*3-V) ≤ μ := by norm_num [p,h,V,μ]
  exact add_nonneg (add_nonneg h1 h2) (mul_nonneg (sub_nonneg.mpr hs)
    (sub_nonneg.mpr (h4.trans h5)))

theorem clock_two {x d : ℚ} {g : Segment} (hg : g ∈ segments)
    (ha : g.a ≤ x) (hb : x ≤ g.c) (hd : 0 ≤ d) (ht : d ≤ 1-x/2) :
    let a := 2-x-2*d
    (k-g.atX x)*x ≤ (2*A-k)*a+L*a*min a ((3-x)/2)
       + 2*d*(μ-p*max 0 (h*min 3 (x+2*a)-V)) := by
  intro a
  have h1 : a ≤ 2-x := by unfold a; linarith only [hd]
  have h2 : 0 ≤ a := by unfold a; linarith only [ht]
  have h3 : x ≤ 2 := hb.trans (ordered lines hg).2.2
  rw [show 2*d=2-x-a by unfold a;ring]
  change (k-g.atX x)*x ≤ funding x a
  rcases List.mem_append.mp hg with hr|hr
  · obtain ⟨u,v⟩ := ramp_sign hr ha hb
    rcases le_total (x+2*a) 3 with h4|h4
    · exact small _ _ _ h4 u v
    · exact (small _ _ _ (show x+2*((3-x)/2) ≤ 3 by linarith only) u v).trans
        (reduce_funding _ _ h1 h4)
  · simp only [List.mem_singleton] at hr
    subst g
    simp [Segment.atX,plateau]
    exact plain_funding h3 h2 h1


private theorem globalQuad {a b c : ℚ} (ha : 0 < a) (hb : 0 ≤ 4*a*c-b^2) (x : ℚ) :
    0 ≤ a*x^2 + b*x + c := by
  rw [← mul_nonneg_iff_of_pos_left (show 0 < 4*a by positivity)]
  linarith only [sq_nonneg (2*a*x+b),hb]

private theorem threeNum (z : ℚ) (hz : z=0 ∨ z=p) (b : ℚ) :
    0 ≤ b*(3*A+3*L*b-2*k)+(1-b)*3*(μ₃-z*(3*h*b-V₃)) := by
  have hh := globalQuad (a:=3*L+9*z*h) (b:=3*A-2*k-3*μ₃-9*z*h-3*z*V₃)
      (c:=3*μ₃+3*z*V₃)
      (by rcases hz with rfl|rfl <;> norm_num [L,h,p])
      (by rcases hz with rfl|rfl <;> norm_num [L,h,p,k,A,μ₃,V₃,Relay.z]) b
  linarith only [hh]

theorem clock_three (b : ℚ) :
    0 ≤ b*(3*A+3*L*b-2*k)+(1-b)*3*(μ₃-p*max 0 (3*h*b-V₃)) := by
  rcases le_total (3*h*b-V₃) 0 with e|e
  · rw [max_eq_left e,mul_zero]
    simpa using threeNum 0 (Or.inl rfl) b
  · rw [max_eq_right e]
    exact threeNum p (Or.inr rfl) b

theorem overall :
    2*z^2+2*(1-z)/(1-1/100000)+9/100000*k+250*ε+J*r/1000000
    ≤ r-3/100000 := by
  norm_num [z,k,r,ε,J,p]

theorem steps :
    (2-r)*(1+p*1000000) < (5116849408:ℚ)*(3/100000) := by
  norm_num [r,p]

end Relay

