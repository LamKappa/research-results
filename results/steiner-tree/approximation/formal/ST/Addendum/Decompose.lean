import ST.Addendum.Cut
/-! Rank-preserving decomposition into full components. Each recursive
    call uses a strict subset of the physical edges. No metric closure,
    genericity assumption or positivity of all prices is required. -/
namespace ST.Full
open KSum Physical
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {G : Network V E} {T Q : Finset V} {c : E → ℝ} {F : Finset E}

theorem mem {i : Index V E} : i ∈ cols G T ↔ Component G T i.1 i.2 := by
  classical
  simp [cols]

noncomputable def load (G : Network V E) (T : Finset V) (y : Index V E → ℝ) (p : V → V) :=
  ∑ i ∈ cols G T, y i * rank i.1 p

def Supply (G : Network V E) (T Q : Finset V) (c : E → ℝ) (z : ℝ) :=
  ∃ y : Index V E → ℝ,
    (∀ i∈cols G T, 0 ≤ y i) ∧ (∀ p, rank Q p ≤ load G T y p) ∧ total G T c y ≤ z

theorem atom (k : Component G T Q F) : Supply G T Q c (bill c F) := by
  let y := fun i : Index V E => if i=(Q,F) then (1:ℝ) else 0
  have a : (Q,F)∈cols G T := mem.mpr k
  refine ⟨y,fun i _ => ?_,fun p => ?_,?_⟩
  · unfold y; split <;> norm_num
  · simp [load,y,ite_mul,a]
  · simp [total,y,ite_mul,a]

theorem zero (G : Network V E) (T : Finset V) (h : Q.card ≤ 1)
    (hp : ∀ i,0≤c i) (F : Finset E) : Supply G T Q c (bill c F) := by
  refine ⟨fun _ => 0,fun _ _ => le_rfl,fun p => ?_,?_⟩
  · have hq : parts Q p ≤ 1 := Finset.card_image_le.trans h
    simp [load,rank,Nat.sub_eq_zero_of_le hq]
  simpa [total,bill] using (Finset.sum_nonneg (s:=F) fun i _ => hp i)

theorem weaken {H : Finset E} (hp : ∀ i,0≤c i) (sub : H ⊆ F)
    (r : Supply G T Q c (bill c H)) : Supply G T Q c (bill c F) := by
  obtain ⟨y,nn,b,le⟩ := r
  exact ⟨y,nn,b,le.trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => hp i)⟩

theorem join (s : Cut G T Q F)
    (a : Supply G T s.X c (bill c s.A)) (b : Supply G T s.Y c (bill c s.B)) :
    Supply G T Q c (bill c F) := by
  obtain ⟨x,nx,sx,cx⟩ := a
  obtain ⟨y,ny,sy,cy⟩ := b
  refine ⟨fun i => x i + y i,fun i h => add_nonneg (nx i h) (ny i h),fun p => ?_,?_⟩
  · simp only [load,add_mul,Finset.sum_add_distrib]
    exact (s.bound p).trans (add_le_add (sx p) (sy p))
  simp only [total,add_mul,Finset.sum_add_distrib]
  exact (add_le_add cx cy).trans_eq (s.cost c)

/-- Any connected support can be replaced, without changing the LP bounds
    adversely, by a family having no internal terminal. -/
theorem decompose (hp : ∀ i,0 ≤ c i) (sub : Q ⊆ T) (span : spans G F Q) :
    Supply G T Q c (bill c F) := by
  classical
  induction F using Finset.strongInductionOn generalizing Q with
  | _ F ih =>
    by_cases small : Q.card≤1
    · exact zero G T small hp F
    obtain ⟨H,inside,t⟩ := prune_tree span
    by_cases full : H=F
    case neg =>
      have less : H ⊂ F := ⟨inside,fun j => full (Finset.Subset.antisymm inside j)⟩
      exact weaken hp inside (ih H less sub t.1)
    subst H
    by_cases bad : ∃ v, Leaf G F v ∧ v∉Q
    · obtain ⟨v,hv,out⟩ := bad
      obtain ⟨J,j,k⟩ := remove_leaf t hv out
      exact weaken hp j.1 (ih J j sub k)
    by_cases has : Fork G T F
    · obtain ⟨s⟩ := split_fork t sub has
      exact join s (ih s.A s.subA s.onlyX s.spanX) (ih s.B s.subB s.onlyY s.spanY)
    exact atom (component sub (by omega) t has (fun v leaf => by_contra fun n =>
      bad ⟨v,leaf,n⟩))

end ST.Full
