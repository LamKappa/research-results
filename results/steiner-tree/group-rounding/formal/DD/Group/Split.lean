import DD.Group.Pack
import DD.Group
/-! Rooted grouping from §1.1 (LZZZ §4).
Carry at most ℓ-1 leaves up; a completed bundle pays for the extra
root connection out of the size of that bundle. -/
namespace DD.Groups
open KSum Normalize Physical Finset
variable {V I E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {w : E → ℝ} {r v u : V} {cap d : ℝ}
    {J : Finset I} {body : I → Finset V} {c : I → ℝ} {l : ℕ}
    {S T U : Finset V} {x y : ℝ}

theorem lift (a : Access G w T {v} x) (e : Route G w u v y)
    (hw : ∀ i, 0 ≤ w i) : Access G w T {u} (x+y) := by
  have b : Access G w T (insert v ∅) x := by simpa using a
  simpa using b.raiseOpen e hw

theorem merge (a : Access G w S {v} x) (b : Access G w T {v} y)
    (hw : ∀ i, 0 ≤ w i) : Access G w (S ∪ T) {v} (x+y) := by
  simpa only [union_idempotent] using a.parallel b hw

theorem landed (a : Access G w T {r} x) :
    ∃ F, spans G F (insert r T) ∧ bill w F ≤ x := by
  obtain ⟨F,hf,f⟩ := a
  have hit (u) (hu : u ∈ insert r T) : Reach G F u r := by
    rcases mem_insert.mp hu with eq|m
    · rw [eq]
    obtain ⟨s,hs,p⟩ := f u m
    rwa [mem_singleton.mp hs] at p
  exact ⟨F,fun a ha b hb => (hit a ha).trans (reversePath (hit b hb)),hf⟩

structure Scheme (J : Finset I) (body : I → Finset V) (c : I → ℝ)
    (G : Network V E) (w : E → ℝ) (U : Finset V) (r : V) (l : ℕ) (d : ℝ) : Prop where
  two : 2 ≤ l
  nonneg : 0 ≤ d
  fees : ∀ i, 0 ≤ w i
  attach : ∀ v, Route G w r v (l*d)
  menu : ∀ T ⊆ U, T.Nonempty → T.card ≤ 2*l-2 → ∃ i ∈ J, body i = T ∧
    ∀ F, spans G F (insert r T) → c i ≤ bill w F

variable {H : Scheme J body c G w U r l d}
theorem Scheme.buy (m : Scheme J body c G w U r l d)
    (ha : T ⊆ U) (cnt : T.card ≤ 2*l-2) (a : Access G w T {r} x) : Pack J body c T x := by
  obtain ⟨F,hf,le⟩ := landed a
  by_cases ne : T.Nonempty
  · obtain ⟨i,hi,ei,p⟩ := m.menu T ha ne cnt
    exact Pack.one hi ei ne ((p F hf).trans le)
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact Pack.empty.weaken ((bill_nn m.fees _).trans le)

/-- The unfinished remainder has its own actual route to the current site.
All other leaves have been settled into disjoint complete groups. -/
def Residual (J : Finset I) (body : I → Finset V) (c : I → ℝ)
    (G : Network V E) (w : E → ℝ) (l : ℕ) (d : ℝ) (v : V) (T : Finset V) (z : ℝ) : Prop :=
  ∃ B A : Finset V, B ∪ A = T ∧ Disjoint B A ∧ A.card < l ∧
    ∃ p a : ℝ, Pack J body c B p ∧ Access G w A {v} a ∧ p+a ≤ z+B.card*d

theorem split {t : BTree V} (m : Scheme J body c G w U r l d)
    (rt : t.Routed (Route G w)) (nd : t.labels.Nodup) (sub : Twig.labels t ⊆ U) :
    Residual J body c G w l d t.root (Twig.labels t) t.cost := by
  induction t with
  | tip a =>
    have hl := m.two
    refine ⟨∅,{a},by simp,by simp,by simp;omega,0,0,Pack.empty,?_,?_⟩
    · exact Access.free (Subset.refl _)
    · simp [BTree.cost]
  | fork v i a j b il ir =>
    obtain ⟨si,ti,sj,tj⟩ := rt
    rw [BTree.labels,List.nodup_append'] at nd
    rw [Twig.labels_fork,union_subset_iff] at sub
    have dis : Disjoint (Twig.labels i) (Twig.labels j) := by
      rw [disjoint_left]
      intro z zl zr
      exact nd.2.2 (List.mem_toFinset.mp zl) (List.mem_toFinset.mp zr)
    obtain ⟨B,A,he,hdis,ha,p,z,done,link,lc⟩ := il si nd.1 sub.1
    obtain ⟨D,C,he',hdis',hc,q,y,done',link',rc⟩ := ir sj nd.2.1 sub.2
    rw [←he,←he',disjoint_union_left,disjoint_union_right,disjoint_union_right] at dis
    have bil := Pack.union done done' dis.1.1
    have road := merge (lift link ti m.fees) (lift link' tj m.fees) m.fees
    have all : B ∪ D ∪ (A ∪ C) = Twig.labels (.fork v i a j b) := by
      rw [Twig.labels_fork,←he,←he'];ext;simp only [mem_union];tauto
    have dd : Disjoint (B ∪ D) (A ∪ C) := by
      rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨hdis,dis.1.2⟩,dis.2.1.symm,hdis'⟩
    have mcost : p+q+(z+a+(y+b)) ≤ (BTree.fork v i a j b).cost + (B ∪ D).card*d := by
      rw [BTree.cost,card_union_of_disjoint dis.1.1,Nat.cast_add]
      linarith only [lc,rc]
    by_cases small : (A ∪ C).card < l
    · exact ⟨_,_,all,dd,small,_,_,bil,road,mcost⟩
    have size : (A ∪ C).card ≤ 2*l-2 := by
      have n := card_union_le A C;omega
    have useAC : A ∪ C ⊆ U := by
      rw [union_subset_iff]
      exact ⟨(show A ⊆ Twig.labels i by rw [←he];exact subset_union_right).trans sub.1,
        (show C ⊆ Twig.labels j by rw [←he'];exact subset_union_right).trans sub.2⟩
    have joined := m.buy useAC size (lift road (m.attach v) m.fees)
    have paid := bil.union joined dd
    have d0 := m.two
    refine ⟨_,∅,by rw [union_empty];exact all,by simp,by simp;omega,_,0,paid,
      Access.free (empty_subset _),?_⟩
    rw [card_union_of_disjoint dd,Nat.cast_add]
    have nn : (l:ℝ) ≤ (A ∪ C).card := by exact_mod_cast le_of_not_gt small
    linarith only [mcost,mul_le_mul_of_nonneg_right nn m.nonneg]

theorem finish (m : Scheme J body c G w U r l d)
    (q : Residual J body c G w l d v U x) (s : Route G w r v y) :
    Pack J body c U (x+y+U.card*d) := by
  obtain ⟨B,A,eq,dis,size,p,a,bp,ap,le⟩ := q
  have ss : A ⊆ U := by rw [←eq];exact subset_union_right
  have ll := m.two
  have z := m.buy ss (by omega) (lift ap s m.fees)
  rw [←eq]
  refine (bp.union z dis).weaken ?_
  rw [card_union_of_disjoint dis,Nat.cast_add]
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.card) m.nonneg]

theorem from_graph (m : Scheme J body c G w U r l d)
    {B : Finset E} (ne : U.Nonempty) (sp : spans G B (insert r U)) :
    Pack J body c U (bill w B + U.card*d) := by
  obtain ⟨t,y,_,_,s,h,cost,nd,e⟩ := normalize m.fees ne sp
  have b := split m h nd e.le
  rw [e] at b
  exact (finish m b s).weaken (add_le_add cost le_rfl)
end DD.Groups
