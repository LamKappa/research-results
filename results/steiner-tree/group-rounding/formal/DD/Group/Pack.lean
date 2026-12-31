import DD.LLP.Rows
import DD.Physical

/-! Integral partition vectors. The rank bound is on the individual
blocks, never on the total number of blocks. -/
namespace DD.Groups
open Finset Clock
variable {V I : Type} [DecidableEq V]
variable {G : I → Finset V} {J : Finset I} {c : I → ℝ}
    {S T : Finset V} {p q : ℝ}

def Pack (J : Finset I) (G : I → Finset V) (c : I → ℝ) (T : Finset V) (p : ℝ) : Prop :=
  ∃ x : I → ℚ, (∀ i ∈ J, x i = 0 ∨ (x i = 1 ∧ G i ⊆ T ∧ (G i).Nonempty)) ∧
    (∀ v, mu J G x {v} = if v ∈ T then 1 else 0) ∧
    (∑ i ∈ J, c i * (x i : ℝ)) ≤ p

theorem Pack.empty : Pack J G c ∅ 0 :=
  ⟨fun _ => 0, fun _ _ => .inl rfl,by simp [mu],by simp⟩

theorem Pack.weaken (a : Pack J G c T p) (le : p ≤ q) : Pack J G c T q := by
  obtain ⟨x,h1,h2,h3⟩ := a
  exact ⟨x,h1,h2,h3.trans le⟩

theorem Pack.one {i : I} (m : i ∈ J) (e : G i = T) (ne : T.Nonempty)
    (le : c i ≤ p) : Pack J G c T p := by
  classical
  refine ⟨fun j => if j=i then 1 else 0,?_,?_,?_⟩
  · intro j _
    by_cases s : j=i
    · subst j; exact .inr ⟨ite_eq_left rfl,e.le,e.symm ▸ ne⟩
    · exact .inl (ite_eq_right s)
  · intro v
    unfold mu
    rw [sum_eq_single_of_mem i m]
    · by_cases u : v ∈ T <;> simp [e,u]
    · intro j _ h; simp [h]
  · rw [sum_eq_single_of_mem i m]
    · simpa using le
    · intro j _ h; simp [h]

theorem Pack.union (a : Pack J G c S p) (b : Pack J G c T q)
    (dis : Disjoint S T) : Pack J G c (S ∪ T) (p+q) := by
  obtain ⟨x,xh,xc,xp⟩ := a
  obtain ⟨y,yh,yc,yp⟩ := b
  refine ⟨fun i => x i + y i,?_,?_,?_⟩
  · intro i m
    rcases xh i m with e|⟨e,s,ne⟩ <;> rcases yh i m with f|⟨f,t,nt⟩
    · exact Or.inl (by simp [e,f])
    · exact Or.inr ⟨by simp [e,f],t.trans subset_union_right,nt⟩
    · exact Or.inr ⟨by simp [e,f],s.trans subset_union_left,ne⟩
    · obtain ⟨u,hu⟩ := ne
      exact (disjoint_left.mp dis (s hu) (t hu)).elim
  · intro v
    have e : mu J G (fun i => x i + y i) {v} = mu J G x {v} + mu J G y {v} := by
      unfold mu
      rw [←sum_add_distrib]
      exact sum_congr rfl (fun i _ => by split <;> simp)
    rw [e,xc,yc]
    by_cases u : v ∈ S
    · simp [u,disjoint_left.mp dis u]
    · simp [u]
  · simp only [Rat.cast_add,mul_add,sum_add_distrib]
    exact add_le_add xp yp

theorem Pack.valid {k : ℕ} (sub : ∀ i ∈ J, G i ⊆ T) (size : ∀ i ∈ J, (G i).card ≤ k)
    (a : Pack J G c T p) :
    ∃ x : I → ℚ, Valid J G x T k ∧ (∑ i ∈ J, c i * (x i : ℝ)) ≤ p := by
  classical
  obtain ⟨x,h,m,pay⟩ := a
  have nn (i) (hi : i ∈ J) : 0 ≤ x i := by
    rcases h i hi with e|e
    · exact e.ge
    · rw [e.1];norm_num
  have f : Cover J G x T := ⟨nn,fun v mv => (m v).trans (ite_eq_left mv)⟩
  refine ⟨x,⟨f,sub,size,?_⟩,pay⟩
  intro B inc ne _
  obtain ⟨i,mi,pi,hit⟩ := f.live inc ne
  have xi := ((h i mi).resolve_left pi.ne').1
  have ge := f.lower inc ne
  by_cases all : B ⊆ G i
  · have s : 1 ≤ sigma J G x B := by
      have u : (if B ⊆ G i then x i else 0) = 1 := by rw [ite_eq_left all,xi]
      rw [←u]
      exact single_le_sum (f:=fun j => if B ⊆ G j then x j else 0)
        (fun j hj => by split;exact nn j hj;exact le_rfl) mi
    linarith
  · obtain ⟨v,hv,nv⟩ := not_subset.mp all
    obtain ⟨j,mj,pj,dj⟩ := f.live (singleton_subset_iff.mpr (inc hv)) (singleton_nonempty v)
    have xj := ((h j mj).resolve_left pj.ne').1
    have vj : v ∈ G j := by simpa using dj
    have neq : i ≠ j := by rintro rfl;exact nv vj
    let r := fun j => if Disjoint B (G j) then 0 else x j
    have u : ({i,j} : Finset I) ⊆ J := by simp [insert_subset_iff,mi,mj]
    have l : (∑ k ∈ ({i,j} : Finset I), r k) ≤ mu J G x B :=
      sum_le_sum_of_subset_of_nonneg u fun i hi _ => by unfold r;split;exact le_rfl;exact nn _ hi
    have rj : ¬ Disjoint B (G j) := fun d => disjoint_left.mp d hv vj
    rw [sum_insert (by simpa using neq),sum_singleton] at l
    have b0 : 0 ≤ sigma J G x B :=
      sum_nonneg (fun k mk => by split;exact nn _ mk;exact le_rfl)
    simp only [r,ite_eq_right rj,ite_eq_right hit,xi,xj] at l
    linarith

end DD.Groups
