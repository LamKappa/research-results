import Candidate.PriceMinimum
namespace OnlineRTSP.Polytope

theorem canonical_den {t : Rat} {u d : Nat} (dp : 0 < d)
    (e : t*d=(u:Rat)) : t.den ≤ d := by
  have nd : (d:Int) ≠ 0 := by omega
  have pos := Rat.natCast_pos.mpr dp
  have q : Rat.divInt (u:Int) (d:Int)=t := by
    rw [Rat.divInt_eq_div,Rat.intCast_natCast,Rat.intCast_natCast,←e,
      Rat.mul_div_cancel (Rat.ne_of_gt pos)]
  obtain ⟨k,n,_,b⟩ := Rat.divInt_num_den nd q
  have v := congrArg Int.natAbs b
  rw [Int.natAbs_mul] at v
  change d=t.den*k.natAbs at v
  rw [v]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr n)

theorem denominator_payment (x : Rat) : (x.den:Rat)*x=(x.num:Rat) := by
  have q := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at q
  have k := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero x.den_nz)
  rw [Rat.mul_comm]
  exact (congrArg (· * (x.den:Rat)) q.symm).trans (Rat.div_mul_cancel (Rat.ne_of_gt k))

variable {I : Type} [DecidableEq I] {pool l : List I} {P : List (Plane I)}
    {B K D : Nat} {i : I}

def freeze (w : I → Nat) (q : Rat) : Plane I :=
  ⟨(priceRow w q.den 0).normal,q.num⟩

omit [DecidableEq I] in
theorem pinned_row (l : List I) (w : I → Nat) (q : Rat) (x : Vec I) :
    value l x (freeze w q) = (q.den:Rat)*result l w x := row_value l w x q.den 0

omit [DecidableEq I] in
theorem gate_bounded (width : modest l K P) (w : I → Nat) {q : Rat} (bound : q.den ≤ D) :
    modest l (rowSize l K w D) (face (freeze w q) P) := by
  intro a m j t
  rcases List.mem_cons.mp m with rfl|m
  · have ub : mag (normal (priceRow w q.den 0) j) ≤ (rowSize l K w q.den:Rat) :=
      row_bounded w q.den 0 width _ (.head _) _ t
    apply Rat.le_trans ub
    exact Rat.natCast_le_natCast.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) K)
  · exact modest_increase width (Nat.le_add_right ..) a m j t

structure Restricted (l : List I) (B K D : Nat) (P : List (Plane I)) : Prop where
  valid : Substantial l B P
  coefficients : modest l K P
  bound : basic l (boxed l B P) D
  positive : 0 < K

theorem initial_restriction (B : Nat) (ok : Substantial l B P)
    (width : modest l K P) (p : 0 < K) :
    Restricted l B K (gridBound l.length K) P := by
  exact ⟨ok,width,fun _ _ iso => basic_denominator (small_box width p B) iso,p⟩

theorem narrow (all : ∀ v, v ∈ pool) (nd : l.Nodup) (m : i ∈ l)
    (ok : Restricted l B K D P) (w : I → Nat) :
    let q := minimumValue pool l i B K D P w
    let P' := face (freeze w q) P
    Restricted l B (rowSize l K w D) D P' ∧
    (∀ x, valid l (boxed l B P') x → valid l (boxed l B P) x ∧ result l w x=q) ∧
    ∀ x, valid l (boxed l B P) x → q ≤ result l w x := by
  intro q P'
  have ⟨⟨x,a,b,c⟩,least⟩ :=
    exact_minimum all nd m ok.coefficients ok.positive w ok.valid ok.bound
  change result l w x=q at c
  obtain ⟨u,d,dp,k,num,_⟩ := vertex_number nd w ok.bound a b
  have den : q.den ≤ D := by rw [←c];exact Nat.le_trans (canonical_den dp num) k
  have pos : 0 < (q.den:Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have unit : (q.den:Rat)*q=((freeze w q).limit:Rat) := denominator_payment q
  have gate (v : Vec I) (p : valid l (boxed l B P) v) :
      ((freeze w q).limit:Rat) ≤ value l v (freeze w q) := by
    rw [pinned_row,←unit]
    exact Rat.mul_le_mul_of_nonneg_left (least _ p) (Rat.le_of_lt pos)
  have constrain (y : Vec I) (h : valid l (boxed l B P') y) :
      valid l (boxed l B P) y ∧ result l w y=q := by
    obtain ⟨u,t⟩ := (last_face ..).mp h
    rw [pinned_row,←unit] at t
    exact ⟨u,Rat.le_antisymm (Rat.le_of_mul_le_mul_left t pos) (least _ u)⟩
  have fit : valid l (boxed l B P') x := by
    apply (last_face ..).mpr
    refine ⟨a,?_⟩
    rw [pinned_row,c,unit];exact Rat.le_refl
  refine ⟨⟨⟨x,fit⟩,gate_bounded ok.coefficients w den,?_,?_⟩,constrain,least⟩
  · intro y h t
    exact ok.bound y (constrain y h).1 (vertex_kept nd h gate t)
  · exact Nat.lt_of_lt_of_le ok.positive (Nat.le_add_right ..)

end OnlineRTSP.Polytope
