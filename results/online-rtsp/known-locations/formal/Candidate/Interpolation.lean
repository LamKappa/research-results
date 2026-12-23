import Candidate.Endpoints

namespace OnlineRTSP.Pricing

def blend (a b t : Rat) : Rat := (1-t)*a+t*b

theorem blend_mono {a b u v t : Rat} (l : 0 ≤ t) (h : t ≤ 1)
    (a₀ : a ≤ u) (b₀ : b ≤ v) : blend a b t ≤ blend u v t := by
  exact Rat.le_trans (Rat.add_le_add_right.mpr
    (Rat.mul_le_mul_of_nonneg_left a₀ (show 0 ≤ 1-t by grind)))
      (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left b₀ l))

theorem parameter {a b x : Rat} (l : a ≤ x) (h : x ≤ b) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x = blend a b t := by
  by_cases eq : a=b
  · exact ⟨0,by grind,by grind,by unfold blend;grind⟩
  have d : 0 < b-a := by grind
  let t := (x-a)/(b-a)
  have e : t*(b-a) = x-a := Rat.div_mul_cancel (Rat.ne_of_gt d)
  refine ⟨t,?_,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ d
    rw [e];grind
  · apply Rat.le_of_mul_le_mul_right _ d
    rw [e];grind
  · unfold blend;grind

/-- A single interior tangent at one eighth of the interval works for all
    54 records. We charge both endpoints for the square of their distances
    from this tangent point. -/
theorem chord (rho : Nat) (a b t : Rat) :
    base rho (blend a b t) ≤
     blend (base rho a + alpha*((b-a)/8)*((b-a)/8))
        (base rho b + alpha*(7*(b-a)/8)*(7*(b-a)/8)) t := by
  let y := (b-a)*(t-1/8)
  have nn : 0 ≤ y*y := by
    by_cases e : 0 ≤ y
    · exact Rat.mul_nonneg e e
    · have a : 0 ≤ -y := by grind
      have p := Rat.mul_nonneg a a
      grind
  have h := Rat.mul_nonneg (show 0 ≤ alpha from by unfold alpha;grind) nn
  unfold y at h
  unfold base period blend alpha at *
  grind

def InBox (v : Region) (x : Rat) : Prop := unitX v.lo ≤ x ∧ x ≤ unitX (upper v)
def V (v : Region) (t : Rat) : Rat :=
  blend (revenue v.credited v.n v.left) (revenue v.credited v.n (rightSide v)) t
def H (v : Region) (t : Rat) : Rat :=
  blend (pressure v.credited v.premium v.left) (pressure v.credited v.premium (rightSide v)) t

theorem verified_interpolates {v : Region} (ok : verified v = true) {t : Rat} (ht : 0 ≤ t)
    (hu : t ≤ 1) :
    let x := blend (unitX v.lo) (unitX (upper v)) t
    base v.rho x ≤ V v t ∧ H v t ≤ cap v.rho x := by
  obtain ⟨n,_,ord,_,left,right⟩ := valid_region ok
  obtain ⟨_,a₁,b₁⟩ := ends n left
  obtain ⟨_,a₂,b₂⟩ := ends n right
  have b := blend_mono ht hu b₁ b₂
  have eq : unitX (upper v - v.lo) = unitX (upper v) - unitX v.lo := by
    have e := congrArg (fun u : Nat => (u:Rat)) (Nat.sub_add_cancel (Nat.le_of_lt ord))
    simp only [Rat.natCast_add] at e
    unfold unitX
    grind
  have eq' : unitX (7*(upper v-v.lo)) = 7 * (unitX (upper v)-unitX v.lo) := by
    rw [←eq];unfold unitX
    rw [Rat.natCast_mul]
    grind
  rw [eq] at a₁
  rw [eq'] at a₂
  refine ⟨Rat.le_trans (chord ..) (blend_mono ht hu a₁ a₂),?_⟩
  dsimp only [H]
  apply Rat.le_trans b
  unfold blend cap period;grind

theorem table_contains (x : Rat) (a : 0 ≤ x) (b : x ≤ 3) :
    ∃ v ∈ tables, InBox v x := by
  by_cases e : x=3
  · subst x
    refine ⟨dataC2,?_,?_⟩
    · unfold tables
      repeat' first | exact List.mem_cons_self .. | apply List.Mem.tail
    · change unitX 480000 ≤ 3 ∧ 3 ≤ unitX 3000000
      unfold unitX
      grind
  · exact chain_covers all_tables (by unfold unitX;grind) (by unfold unitX;grind)

theorem whole_band (x : Rat) (a : 0 ≤ x) (b : x ≤ 3) :
    ∃ v ∈ tables, InBox v x ∧
    ∀ u ∈ tables, InBox u x →
      ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x = blend (unitX u.lo) (unitX (upper u)) t ∧
        base u.rho x ≤ V u t ∧ H u t ≤ cap u.rho x := by
  obtain ⟨v,hv,box⟩ := table_contains x a b
  refine ⟨v,hv,box,?_⟩
  intro u hu cover
  obtain ⟨t,l,h,e⟩ := parameter cover.1 cover.2
  exact ⟨t,l,h,e,by rw [e]; exact verified_interpolates (chain_verified all_tables _ hu) l h⟩

end OnlineRTSP.Pricing
