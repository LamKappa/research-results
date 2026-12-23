import Candidate.LooseBudget
import Candidate.Tangent

namespace OnlineRTSP.Deterministic
def startOf (j : Nat) := sample j
def sec (j : Nat) := (curve (sample (j+1))-curve (sample j))/step

def node (t u b : Rat) : Row × Rat := (⟨u,b,0⟩,t)
def segment (j : Nat) : Row × Rat :=
  node (sample j) (curve (sample j)-sample j*sec j) (sec j)
def flatZero := node 0 (curve 0) 0
def extension := node (28/100) (curve (28/100)-28/100) 1
def ordinaryRows := flatZero :: ((List.range 48).map segment ++ [extension])
def ordinary := ordinaryRows.map Prod.fst

theorem step_pos : 0 < step := by unfold step;grind

theorem sec_relation (j : Nat) :
    sec j*step = curve (sample (j+1))-curve (sample j) :=
  Rat.div_mul_cancel (Rat.ne_of_gt step_pos)

theorem sec_bound (j : Nat) :
    gradient (sample j) ≤ sec j ∧ sec j ≤ gradient (sample (j+1)) := by
  have a := (fit_error (sample (j+1)) (sample j)).1
  have b := (fit_error (sample j) (sample (j+1))).1
  have s := sec_relation j
  have h := adjacent j
  rw [h] at a b s ⊢
  constructor <;> apply Rat.le_of_mul_le_mul_right _ step_pos <;> grind

theorem segment_chord (j : Nat) {x : Rat} (l : sample j ≤ x) (r : x ≤ sample (j+1)) :
    curve x ≤ (segment j).1.intercept+(segment j).1.slope*x := by
  have h := sec_relation j
  have e := adjacent j
  apply chord l r
  · simp only [segment,node];grind
  · simp only [segment,node];rw [e] at h ⊢;grind

theorem segment_bounds {j : Nat} (jv : j < 48) :
    (segment j).1.plain ∧ 0 ≤ (segment j).2 ∧ (segment j).2 ≤ 28/100 := by
  obtain ⟨l,r⟩ := sample_range (j:=j) (by omega)
  obtain ⟨s,t⟩ := sample_range (j:=j+1) (by omega)
  obtain ⟨g,_⟩ := slope_bounds l r
  obtain ⟨_,k⟩ := slope_bounds s t
  obtain ⟨gl,gh⟩ := sec_bound j
  have nn : 0 ≤ sec j := by grind
  have hi : sec j ≤ 1 := by grind
  have zero := curve_origin.1
  have f := (fit_error 0 (sample j)).1
  have d := Rat.mul_le_mul_of_nonneg_right gl l
  have up : curve (sample j)-sample j*sec j ≤ 2263/10000000 := by grind
  have lo : 0 ≤ curve (sample j) := by
    have a := (fit_error (sample j) 0).1
    rw [curve_origin.1,curve_origin.2] at a
    grind
  have pb := Rat.mul_nonneg nn (show 0 ≤ 1-sample j by grind)
  have sg : 0 ≤ curve (sample j)-sample j*sec j+sec j := by grind
  have strict : sample j*sec j-curve (sample j) < 1/4 := by
    have secLe : sec j ≤ gradient (sample j) + 42/10*step := by
      have a := (fit_error (sample (j+1)) (sample j)).2
      have e := sec_relation j
      rw [adjacent] at a e
      apply Rat.le_of_mul_le_mul_right _ step_pos
      unfold sq at a
      have := sq_nn step
      unfold sq at *
      grind
    have b := (fit_error 0 (sample j)).2
    have u := Rat.mul_le_mul_of_nonneg_right secLe l
    have m := Rat.mul_nonneg (show 0 ≤ 28/100-sample j by grind)
      (show 0 ≤ 28/100+sample j by grind)
    unfold step at u
    unfold sq at b
    grind
  simp only [segment,node,Row.plain,Row.good]
  grind

theorem ordinary_good {a : Row} (h : a ∈ ordinary) : a.plain := by
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
  simp only [ordinaryRows,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at m
  rcases m with rfl|(⟨j,u,rfl⟩|rfl)
  · have := curve_origin.1
    simp only [flatZero,node,Row.plain,Row.good];grind
  · exact (segment_bounds (List.mem_range.mp u)).1
  · have := curve_end.1
    simp only [extension,node,Row.plain,Row.good];grind

theorem ordinary_covered {p : Rat} (l : 0 ≤ p) (h : p ≤ 28/100) :
    ∃ w ∈ ordinaryRows, 0 ≤ w.2 ∧ w.2 ≤ p ∧
      curve p ≤ w.1.intercept+w.1.slope*p := by
  obtain ⟨j,hj,x,y⟩ := near_ordinary l h
  refine ⟨segment j,?_,(segment_bounds hj).2.1,x,segment_chord j x y⟩
  exact .tail _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)))

def discountRows (cap uplift fraction : Rat) (v : Row × Rat) : List Row :=
  [⟨v.1.intercept-cap*sq v.2,v.1.slope,0⟩,
   ⟨v.1.intercept+uplift*sq v.2,v.1.slope,fraction*sq v.2⟩]

def oldRows := ordinaryRows.flatMap (discountRows (2/10) (44/1000) (56/100))
def tangentNode (k : Rat) (j : Nat) :=
  let t := sample j
  let a := curve t-t*gradient t+k*sq t+2/100000
  if j=0 then node 0 (a+5/100000) 0 else node t a (gradient t-k*t)

def tangentRows (k cap uplift fraction : Rat) :=
  ((List.range 49).map (tangentNode k) ++ [extension]).flatMap (discountRows cap uplift fraction)
def narrow := tangentRows (24/100) (2/10) (44/1000) (56/100)
def wideRows := tangentRows (34/100) (25/100) (76/1000) (67/100)

def quadraticPair (b : Rat) : List Row :=
  let t := sq b/(4*sq (1435/1000))
  [⟨5/10000+(173/100-2*(1435/1000))*t,b,68/100*t⟩,
   ⟨5/10000-sq b/(4*(1407/1000)),b,0⟩]

def quadraticTail : List Row :=
  [⟨5/10000+173/100*sq (28/100)-28/100,1,68/100*sq (28/100)⟩,
   ⟨5/10000+1407/1000*sq (28/100)-28/100,1,0⟩]

def quadraticRows :=
  (List.range 49).flatMap (fun j : Nat => quadraticPair ((j:Rat)/48)) ++ quadraticTail

def mainRows (wide : Bool) := if wide then wideRows else quadraticRows

end OnlineRTSP.Deterministic
