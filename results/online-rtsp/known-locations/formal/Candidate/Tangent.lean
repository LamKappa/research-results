import Candidate.Curve
import Candidate.Interpolation
namespace OnlineRTSP.Deterministic

def step : Rat := 28/100/48
def sample (j : Nat) := (j:Rat)*step
def tangentAt (k discount t x : Rat) :=
  curve t+gradient t*(x-t)-k*t*(x-t)-discount*sq t

theorem neighbors {x : Rat} {n : Nat} (l : 0 ≤ x) (r : x ≤ sample (n+1)) :
    ∃ j, j ≤ n ∧ sample j ≤ x ∧ x ≤ sample (j+1) := by
  induction n with
  | zero =>
    exact ⟨0,Nat.le_refl 0,by unfold sample;simp;grind,r⟩
  | succ n ih =>
    by_cases q : x ≤ sample (n+1)
    · obtain ⟨j,h,w⟩ := ih q
      exact ⟨j,by omega,w⟩
    · exact ⟨n+1,Nat.le_refl _,by grind,r⟩

theorem sample48 : sample 48 = 28/100 := by
  unfold sample step
  simp only [Rat.natCast_ofNat];grind

theorem adjacent (j : Nat) : sample (j+1) = sample j + step := by
  simp only [sample,Rat.natCast_add,Rat.natCast_ofNat]
  grind

theorem sample_range {j : Nat} (h : j ≤ 48) : 0 ≤ sample j ∧ sample j ≤ 28/100 := by
  have hi := Rat.natCast_le_natCast.mpr h
  have lo := Rat.natCast_nonneg (a:=j)
  simp only [Rat.natCast_ofNat] at hi
  unfold sample step
  grind

theorem near_ordinary {x : Rat} (l : 0 ≤ x) (r : x ≤ 28/100) :
    ∃ j, j < 48 ∧ sample j ≤ x ∧ x ≤ sample (j+1) := by
  obtain ⟨j,h,a,b⟩ := neighbors (n:=47) l (by rw [show 47+1=48 from rfl,sample48];exact r)
  exact ⟨j,by omega,a,b⟩

theorem tangent_cost {k q : Rat} (hx : 0 ≤ k) (hq : q ≤ 25/100) (t p : Rat) :
    curve p-q*sq p - tangentAt k q t p ≤
       235/100*sq (p-t) + (k-2*q)*p*(p-t) := by
  have a := (fit_error p t).2
  have b := Rat.mul_nonneg (show 0 ≤ 235/100-21/10-q+k by grind) (sq_nn (p-t))
  unfold tangentAt
  unfold sq at *
  grind

theorem variance {l r x t : Rat} (mean : x=Pricing.blend l r t) :
    Pricing.blend (sq (x-l)) (sq (x-r)) t ≤ sq (r-l)/4 := by
  subst x
  have a := sq_nn ((r-l)*(t-1/2))
  unfold Pricing.blend
  unfold sq at *
  grind

theorem tangent_pair {k q l r x : Rat} (hk : 0 ≤ k) (hq : q ≤ 25/100)
    (xl : l ≤ x) (xr : x ≤ r) (span : r-l = step) :
    curve x-q*sq x ≤ tangentAt k q l x+2/100000 ∨
    curve x-q*sq x ≤ tangentAt k q r x+2/100000 := by
  obtain ⟨t,lo,hi,e⟩ := Pricing.parameter xl xr
  have b := Pricing.blend_mono lo hi (tangent_cost hk hq l x) (tangent_cost hk hq r x)
  have v := variance e
  have cancel : Pricing.blend ((k-2*q)*x*(x-l)) ((k-2*q)*x*(x-r)) t = 0 := by
    unfold Pricing.blend at *
    subst x
    grind
  have w : Pricing.blend (curve x-q*sq x - tangentAt k q l x)
      (curve x-q*sq x - tangentAt k q r x) t ≤ 2/100000 := by
    rw [span] at v
    unfold step sq at v
    unfold Pricing.blend sq at *
    grind
  by_cases a : curve x-q*sq x ≤ tangentAt k q l x+2/100000
  · exact .inl a
  right
  by_cases c : tangentAt k q l x ≤ tangentAt k q r x
  · have y := Rat.mul_nonneg (show 0 ≤ 1-t by grind)
      (show 0 ≤ tangentAt k q r x-tangentAt k q l x by grind)
    unfold Pricing.blend at w
    grind
  · have y := Rat.mul_nonneg lo
      (show 0 ≤ tangentAt k q l x-tangentAt k q r x by grind)
    unfold Pricing.blend at w
    grind

theorem tangent_grid {k q x : Rat} (hk : 0 ≤ k) (hq : q ≤ 25/100)
    (xl : 0 ≤ x) (xr : x ≤ 28/100) :
    ∃ j, j ≤ 48 ∧ (j=0 → x ≤ step) ∧
    curve x-q*sq x ≤ tangentAt k q (sample j) x+2/100000 := by
  obtain ⟨j,v,a,b⟩ := near_ordinary xl xr
  rcases tangent_pair hk hq a b (by rw [adjacent];grind) with c|c
  · refine ⟨j,by omega,?_,c⟩
    intro h
    subst j
    rw [adjacent] at b
    have k : sample 0=0 := by unfold sample;simp
    rw [k] at b
    grind
  · exact ⟨j+1,by omega,by omega,c⟩

end OnlineRTSP.Deterministic
