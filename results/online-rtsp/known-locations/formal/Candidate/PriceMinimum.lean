import Candidate.FaceSearch
namespace OnlineRTSP.Polytope

def lowerBound (D j : Nat) := 1+max 0 (((j:Rat)-1)/(grid D:Rat))
def upperBound (D j : Nat) := 1+(j:Rat)/(grid D:Rat)
def extractNumber (D H j : Nat) :=
  simplest (EuclidCount D (H+1)) (lowerBound D j) (upperBound D j) - 1

theorem grid_pos (D : Nat) : 0 < (grid D:Rat) :=
  Rat.natCast_pos.mpr (Nat.zero_lt_succ _)

theorem extracted {D H u v j : Nat} {x : Rat} (base : 0 ≤ x)
    (num : u ≤ H*D) (den : v ≤ D) (pv : 0<v) (eq : x*v=u)
    (low : (j:Rat) ≤ (grid D:Rat)*x+1) (high : (grid D:Rat)*x ≤ j) :
    extractNumber D H j = x := by
  have p := grid_pos D
  have a : ((j:Rat)-1)/grid D ≤ x := by
    apply Rat.le_of_mul_le_mul_right _ p;rw [Rat.div_mul_cancel (Rat.ne_of_gt p)];grind
  have b : x ≤ (j:Rat)/grid D := by
    apply Rat.le_of_mul_le_mul_right _ p;rw [Rat.div_mul_cancel (Rat.ne_of_gt p)];grind
  have w : Witness (lowerBound D j) (upperBound D j) (1+x) (u+v) v := by
    unfold lowerBound upperBound
    refine ⟨by grind,by grind,pv,?_⟩
    rw [Rat.natCast_add];grind
  have span : (upperBound D j-lowerBound D j)*grid D ≤ 1 := by
    have q : ((j:Rat)-1)/grid D ≤ max 0 (((j:Rat)-1)/grid D) := by grind
    have z := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt p)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at z
    have n := Rat.div_mul_cancel (a:=(j:Rat)) (Rat.ne_of_gt p)
    unfold upperBound lowerBound;grind
  have nn : 1 ≤ lowerBound D j := by unfold lowerBound;grind
  have t : u+v ≤ (H+1)*D := by rw [Nat.add_mul,Nat.one_mul];omega
  rw [extractNumber,reconstructed w nn t den span];grind

variable {I : Type} [DecidableEq I] {l pool : List I} {i : I} {x y : Vec I}
    {P : List (Plane I)} {B K D : Nat}

def bestNumerator (pool l : List I) (i : I) (B K D : Nat) (P : List (Plane I)) (w : I → Nat) :=
  binaryMin (searchPlane pool l i B K D P w) (grid D*objectiveBound l B w)

def minimumValue (pool l : List I) (i : I) (B K D : Nat) (P : List (Plane I)) (w : I → Nat) :=
  extractNumber D (objectiveBound l B w) (bestNumerator pool l i B K D P w)

theorem optimized_top (all : ∀ v, v ∈ pool) (nd : l.Nodup) (m : i ∈ l)
    (width : modest l K P) (pos : 0 < K) (w : I → Nat) (D : Nat) (good : Substantial l B P) :
    let j := bestNumerator pool l i B K D P w
    (∃ z, valid l (boxed l B P) z ∧ (grid D:Rat)*result l w z ≤ j) ∧
    ∀ x, valid l (boxed l B P) x → (j:Rat) ≤ (grid D:Rat)*result l w x+1 := by
  let hit := searchPlane pool l i B K D P w
  have check := probe_iff all nd m width pos w D
  have mono : Upward hit := by
    intro r s u v
    obtain ⟨a,b,c⟩ := (check r B).mp v
    exact (check _ _).mpr ⟨a,b,Rat.le_trans c (Rat.natCast_le_natCast.mpr u)⟩
  have top : hit (grid D*objectiveBound l B w)=true := by
    obtain ⟨z,h⟩ := good
    apply (check _ _).mpr
    refine ⟨z,h,?_⟩
    rw [Rat.natCast_mul]
    exact Rat.mul_le_mul_of_nonneg_left (objective_box nd w h).2 Rat.natCast_nonneg
  intro j
  have ⟨u,best⟩ := optimize mono top
  refine ⟨(check j B).mp u,?_⟩
  intro y v
  by_cases k : j=0
  · rw [k]
    have b := Rat.mul_nonneg (Rat.natCast_nonneg (a:=grid D)) (objective_box nd w v).1
    grind
  · have c : ((j-1:Nat):Rat) + 1 = (j:Rat) := by
      have t := Rat.natCast_add (j-1) 1
      rw [Nat.sub_add_cancel (by omega)] at t
      exact t.symm
    by_cases e : (grid D:Rat)*result l w y ≤ ((j-1:Nat):Rat)
    · have small : j ≤ j-1 := best _ ((check _ _).mpr ⟨y,v,e⟩)
      omega
    · grind

theorem exact_minimum (all : ∀ v, v ∈ pool) (nd : l.Nodup) (m : i ∈ l)
    (width : modest l K P) (pos : 0 < K) (w : I → Nat) (good : Substantial l B P)
    (heights : basic l (boxed l B P) D) :
    let u := minimumValue pool l i B K D P w
    (∃ z, valid l (boxed l B P) z ∧ isolated l (boxed l B P) z ∧ result l w z=u) ∧
    ∀ y, valid l (boxed l B P) y → u ≤ result l w y := by
  have bound := within_box nd B P
  let j := bestNumerator pool l i B K D P w
  obtain ⟨⟨x,u,le⟩,v⟩ := optimized_top all nd m width pos w D good
  obtain ⟨z,a,b,c⟩ := dominant_vertex bound u (Join.cents w)
  have less : (grid D:Rat)*result l w z ≤ j :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left c Rat.natCast_nonneg) le
  obtain ⟨r,s,sp,sb,re,top⟩ := vertex_number nd w heights a b
  have eq : minimumValue pool l i B K D P w=result l w z :=
    extracted (objective_box nd w a).1 top sb sp re (v z a) less
  refine ⟨⟨z,a,b,eq.symm⟩,?_⟩
  intro y h
  obtain ⟨t,ty,iso,lower⟩ := dominant_vertex bound h (Join.cents w)
  apply Rat.le_trans _ lower
  rw [eq]
  change result l w z ≤ result l w t
  obtain ⟨l',k,kp,kb,te,_⟩ := vertex_number nd w heights ty iso
  by_cases small : result l w t < result l w z
  · have impossible := rational_gap small te re kp sp kb sb
    have prev := v t ty
    change (j:Rat) ≤ _ at prev
    grind
  · exact Rat.not_lt.mp small

end OnlineRTSP.Polytope
