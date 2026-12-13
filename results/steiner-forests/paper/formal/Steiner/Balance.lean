import KSum

/- Common definitions for exchanges on undirected edge IDs. Only vertices
in T are counted. Vertices of V outside T are allowed as unused names. -/
namespace KSum.Balanced
open Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def nodes (G : Network V E) (A : Finset E) : Finset V :=
  A.biUnion (fun e => {(G.ends e).1,(G.ends e).2})

def Tree (G : Network V E) (T : Finset V) (A : Finset E) : Prop :=
  Forest G A ∧ nodes G A ⊆ T ∧ spans G A T

def block (G : Network V E) (C : Finset E) : Prop :=
  spans G C (nodes G C)

def atRoot (G : Network V E) (o : V) (R X : Finset E) : Prop :=
  ∀ e ∈ X ∩ R, (G.ends e).1 = o ∨ (G.ends e).2 = o

def red (R X : Finset E) := (X ∩ R).card

def edgeUnion (P : Finset (Finset E)) := P.biUnion id

structure Pieces (G : Network V E) (R : Finset E) (p : ℕ)
    (Y : Finset E) (P : Finset (Finset E)) : Prop where
  cover : edgeUnion P = Y
  disjoint : (P : Set (Finset E)).PairwiseDisjoint id
  nonempty : ∀ C ∈ P, C.Nonempty
  connected : ∀ C ∈ P, block G C
  size : ∀ C ∈ P, C.card ≤ p
  color : ∀ C ∈ P, red R C ≤ 1

structure Instance (G : Network V E) (T : Finset V) (o : V)
    (R X Y : Finset E) (p : ℕ) (P : Finset (Finset E)) : Prop where
  root : o ∈ T
  old : Tree G T X
  fresh : Tree G T Y
  apart : Disjoint X Y
  same : red R X = red R Y
  oldRed : atRoot G o R X
  newRed : atRoot G o R Y
  pieces : Pieces G R p Y P

def LeftTree (G : Network V E) (T : Finset V) (X D I : Finset E) :=
  Tree G T ((X \ D) ∪ I)

structure First (G : Network V E) (T : Finset V) (R X Y : Finset E)
    (p : ℕ) (P A : Finset (Finset E)) (D : Finset E) : Prop where
  someBlock : A.Nonempty
  subset : A ⊆ P
  few : A.card ≤ p + 1
  oldSubset : D ⊆ X
  size : D.card = (edgeUnion A).card
  color : red R D = red R (edgeUnion A)
  forward : LeftTree G T X D (edgeUnion A)
  backward : LeftTree G T Y (edgeUnion A) D

/-- Homogeneous equations on two potentials. Each flexible edge tests
the sum of the potentials. The fixed edge sets test them separately. -/
def Flat (G : Network V E) (F : Finset E) (x : V → ℤ) : Prop :=
  ∀ e ∈ F, x (G.ends e).1 = x (G.ends e).2

def Rigid (G : Network V E) (T : Finset V) (o : V) (L H B : Finset E) :=
  ∀ x y : V → ℤ, x o = 0 → y o = 0 → Flat G L x → Flat G H y →
    Flat G B (fun v => x v + y v) → ∀ v ∈ T, x v = 0 ∧ y v = 0

end KSum.Balanced

/-!
# From two-way exchanges to a balanced partition

The edge type is fixed throughout the recursion. Only the endpoints of
the remaining edge IDs change under contraction. In particular, no
simplicity or nondegeneracy hypothesis on the ambient network is needed.
-/

namespace KSum.Balanced
open Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- Each exchange is valid separately with respect to the original tree.
The inserted edges partition the union of the prescribed blocks. -/
structure Grouping (G : Network V E) (T : Finset V) (R X : Finset E)
    (p : ℕ) (P : Finset (Finset E)) (S : Finset (Finset (Finset E) × Finset E)) : Prop where
  groups : S.biUnion Prod.fst = P
  removed : S.biUnion Prod.snd = X
  inserted : S.biUnion (fun g => edgeUnion g.1) = edgeUnion P
  groupsDisjoint : (S : Set (Finset (Finset E) × Finset E)).PairwiseDisjoint Prod.fst
  removedDisjoint : (S : Set (Finset (Finset E) × Finset E)).PairwiseDisjoint Prod.snd
  insertedDisjoint : (S : Set (Finset (Finset E) × Finset E)).PairwiseDisjoint (fun g => edgeUnion g.1)
  someBlock : ∀ g ∈ S, g.1.Nonempty
  oldNonempty : ∀ g ∈ S, g.2.Nonempty
  newNonempty : ∀ g ∈ S, (edgeUnion g.1).Nonempty
  few : ∀ g ∈ S, g.1.card ≤ p + 1
  size : ∀ g ∈ S, g.2.card = (edgeUnion g.1).card
  color : ∀ g ∈ S, red R g.2 = red R (edgeUnion g.1)
  forward : ∀ g ∈ S, LeftTree G T X g.2 (edgeUnion g.1)

namespace Contraction

/-- Push forward the endpoint table without changing any edge IDs. -/
def project (G : Network V E) (r : V → V) : Network V E :=
  ⟨fun e => (r (G.ends e).1, r (G.ends e).2)⟩

/-- The labels identify exactly the components of the old forest. -/
def Labels (G : Network V E) (D : Finset E) (r : V → V) :=
  ∀ x y, r x = r y ↔ Reach G D x y

theorem labels_exist (G : Network V E) (D : Finset E) : ∃ r, Labels G D r := by
  refine ⟨Kruskal.label (Kruskal.mergers G D.toList), fun x y => ?_⟩
  rw [Kruskal.label_eq, Finset.toList_toFinset]

variable {G : Network V E} {T : Finset V} {D B : Finset E} {r : V → V}

omit [DecidableEq V] in
private theorem project_path (h : Labels G D r) {x y : V}
    (q : Reach G (B ∪ D) x y) : Reach (project G r) B (r x) (r y) := by
  induction q with
  | refl => exact .refl
  | @tail v w _ step ih =>
    obtain ⟨e, he, ends⟩ := step
    rcases Finset.mem_union.mp (show e ∈ B ∪ D by simpa [active] using he) with hb | hd
    · refine .tail ih ⟨e, by simp [active, hb], ?_⟩
      rcases ends with eq | eq
      · exact Or.inl (by simp [project, eq])
      · exact Or.inr (by simp [project, eq])
    · have eq := (h v w).mpr (.tail .refl ⟨e, by simp [active, hd], ends⟩)
      exact eq ▸ ih

omit [DecidableEq V] in
private theorem lift_path (h : Labels G D r) {x v : V}
    (q : Reach (project G r) B (r x) v) :
    ∃ y, r y = v ∧ Reach G (B ∪ D) x y := by
  induction q with
  | refl => exact ⟨x, rfl, .refl⟩
  | @tail u w _ step ih =>
    obtain ⟨y, hy, path⟩ := ih
    obtain ⟨e, he, ends⟩ := step
    have usee : active (B ∪ D) e = true := by
      simpa [active] using Finset.mem_union_left D (show e ∈ B by simpa [active] using he)
    have extend (z : V) (hz : r z = u) : Reach G (B ∪ D) x z :=
      path.trans (reach_mono G Finset.subset_union_right ((h y z).mp (hy.trans hz.symm)))
    rcases ends with eq | eq
    · exact ⟨(G.ends e).2, congrArg Prod.snd eq,
        .tail (extend (G.ends e).1 (congrArg Prod.fst eq)) ⟨e, usee, Or.inl (Prod.eta _)⟩⟩
    · exact ⟨(G.ends e).1, congrArg Prod.fst eq,
        .tail (extend (G.ends e).2 (congrArg Prod.snd eq)) ⟨e, usee, Or.inr (Prod.eta _)⟩⟩

omit [DecidableEq V] in
theorem reach_project_iff (h : Labels G D r) {x y : V} :
    Reach (project G r) B (r x) (r y) ↔ Reach G (B ∪ D) x y := by
  refine ⟨fun q => ?_, project_path h⟩
  obtain ⟨z, hz, path⟩ := lift_path h q
  exact path.trans (reach_mono G Finset.subset_union_right ((h z y).mp hz))

omit [DecidableEq V] in
/-- Contraction preserves acyclicity in both directions. Insertion tests
edge endpoints against exactly the same reachability relation. -/
theorem forest_project_iff (h : Labels G D r) (hd : Forest G D) (apart : Disjoint B D) :
    Forest (project G r) B ↔ Forest G (B ∪ D) := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [Finset.empty_union]
    exact ⟨fun _ => hd, fun _ e he => (Finset.notMem_empty e he).elim⟩
  | @insert e B he ih =>
    obtain ⟨hn, ha⟩ := Finset.disjoint_insert_left.mp apart
    have hne : e ∉ B ∪ D := by simp [he, hn]
    rw [Finset.insert_union, forest_insert_iff _ he, forest_insert_iff _ hne, ih ha]
    exact and_congr_right fun _ => not_congr (reach_project_iff h)

omit [DecidableEq E] in
theorem nodes_project (G : Network V E) (r : V → V) (B : Finset E) :
    nodes (project G r) B = (nodes G B).image r := by
  ext x
  simp only [nodes, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton, project]
  constructor
  · rintro ⟨e, he, hx | hx⟩
    · exact ⟨_, ⟨e, he, Or.inl rfl⟩, hx.symm⟩
    · exact ⟨_, ⟨e, he, Or.inr rfl⟩, hx.symm⟩
  · rintro ⟨u, ⟨e, he, hu | hu⟩, rfl⟩
    · exact ⟨e, he, Or.inl (congrArg r hu)⟩
    · exact ⟨e, he, Or.inr (congrArg r hu)⟩

theorem spans_project_iff (h : Labels G D r) :
    spans (project G r) B (T.image r) ↔ spans G (B ∪ D) T := by
  constructor
  · intro q x hx y hy
    exact (reach_project_iff h).mp
      (q _ (Finset.mem_image_of_mem r hx) _ (Finset.mem_image_of_mem r hy))
  · intro q x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact (reach_project_iff h).mpr (q u hu v hv)

theorem block_project (h : Labels G D r) (hb : block G B) : block (project G r) B := by
  unfold block
  rw [nodes_project, spans_project_iff h]
  exact fun x hx y hy => reach_mono G Finset.subset_union_left (hb x hx y hy)

theorem tree_project (h : Labels G D r) (apart : Disjoint B D)
    (t : Tree G T (B ∪ D)) : Tree (project G r) (T.image r) B := by
  have hd := t.1.mono G Finset.subset_union_right
  refine ⟨(forest_project_iff h hd apart).mpr t.1, ?_, (spans_project_iff h).mpr t.2.2⟩
  rw [nodes_project]
  exact Finset.image_mono r
    ((Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left).trans t.2.1)

theorem tree_expand (h : Labels G D r) (hd : Forest G D) (apart : Disjoint B D)
    (ends : nodes G (B ∪ D) ⊆ T) (t : Tree (project G r) (T.image r) B) :
    Tree G T (B ∪ D) :=
  ⟨(forest_project_iff h hd apart).mp t.1, ends, (spans_project_iff h).mp t.2.2⟩

variable {p : ℕ} {o : V} {R X Y : Finset E} {P A : Finset (Finset E)}

private theorem new_subset (z : Pieces G R p Y P) (a : A ⊆ P) : edgeUnion A ⊆ Y := by
  rw [← z.cover]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ a

/-- A removed block takes all its edges and no edge of a surviving block. -/
theorem remaining_edges (z : Pieces G R p Y P) (a : A ⊆ P) :
    edgeUnion (P \ A) = Y \ edgeUnion A := by
  ext e
  constructor
  · intro he
    refine Finset.mem_sdiff.mpr ⟨new_subset z Finset.sdiff_subset he, ?_⟩
    obtain ⟨C, hc, hec⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hc
    intro hi
    obtain ⟨F, hf, hef⟩ := Finset.mem_biUnion.mp hi
    have neq : C ≠ F := fun eq => hn (eq.symm ▸ hf)
    exact Finset.disjoint_left.mp (z.disjoint hp (a hf) neq) hec hef
  · intro he
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp he
    rw [← z.cover] at hy
    obtain ⟨C, hc, hec⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_biUnion.mpr
      ⟨C, Finset.mem_sdiff.mpr ⟨hc, fun ha => hn (Finset.mem_biUnion.mpr ⟨C, ha, hec⟩)⟩, hec⟩

omit [DecidableEq V] in
private theorem red_remaining (R : Finset E) (a : D ⊆ X) :
    red R (X \ D) = red R X - red R D := by
  unfold red
  rw [← Finset.card_sdiff_of_subset (Finset.inter_subset_inter_right (u := R) a)]
  congr 1
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

omit [DecidableEq V] in
private theorem root_project (r : V → V) (h : atRoot G o R X) (sub : B ⊆ X) :
    atRoot (project G r) (r o) R B := by
  intro e he
  exact (h e (Finset.inter_subset_inter_right sub he)).imp (congrArg r) (congrArg r)

/-- The reverse exchange gives the second tree needed for the next
recursive call. A blue edge may acquire an endpoint at the new root. -/
theorem residual (z : Instance G T o R X Y p P) (w : First G T R X Y p P A D)
    (h : Labels G D r) :
    Instance (project G r) (T.image r) (r o) R (X \ D) (Y \ edgeUnion A) p (P \ A) := by
  refine ⟨Finset.mem_image_of_mem r z.root, ?_, ?_,
    z.apart.mono Finset.sdiff_subset Finset.sdiff_subset, ?_,
    root_project r z.oldRed Finset.sdiff_subset,
    root_project r z.newRed Finset.sdiff_subset, ?_⟩
  · apply tree_project h Finset.sdiff_disjoint
    rw [Finset.sdiff_union_of_subset w.oldSubset]
    exact z.old
  · exact tree_project h (z.apart.symm.mono Finset.sdiff_subset w.oldSubset) w.backward
  · rw [red_remaining _ w.oldSubset, red_remaining _ (new_subset z.pieces w.subset),
      z.same, w.color]
  · exact ⟨remaining_edges z.pieces w.subset,
      z.pieces.disjoint.subset (Finset.coe_subset.mpr Finset.sdiff_subset),
      fun C hc => z.pieces.nonempty C (Finset.sdiff_subset hc),
      fun C hc => block_project h (z.pieces.connected C (Finset.sdiff_subset hc)),
      fun C hc => z.pieces.size C (Finset.sdiff_subset hc),
      fun C hc => z.pieces.color C (Finset.sdiff_subset hc)⟩

/-- A later exchange lifts to the original tree with D still present. -/
theorem lift_exchange (z : Instance G T o R X Y p P) (ds : D ⊆ X) (h : Labels G D r)
    {U I : Finset E} (us : U ⊆ X \ D) (is : I ⊆ Y)
    (fwd : LeftTree (project G r) (T.image r) (X \ D) U I) :
    LeftTree G T X U I := by
  have ud : Disjoint D U := Finset.disjoint_sdiff.mono_right us
  have apart : Disjoint (((X \ D) \ U) ∪ I) D :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.sdiff_disjoint.mono_left Finset.sdiff_subset, z.apart.symm.mono is ds⟩
  have eq : (((X \ D) \ U) ∪ I) ∪ D = (X \ U) ∪ I := by
    ext e
    have h₁ : e ∈ D → e ∈ X := @ds e
    have h₂ : e ∈ D → e ∉ U := @Finset.disjoint_left.mp ud e
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  unfold LeftTree
  rw [← eq]
  refine tree_expand h (z.old.1.mono _ ds) apart ?_ fwd
  rw [eq]
  have sub : (X \ U) ∪ I ⊆ X ∪ Y := Finset.union_subset_union Finset.sdiff_subset is
  refine (Finset.biUnion_subset_biUnion_of_subset_left _ sub).trans ?_
  rw [Finset.union_biUnion]
  exact Finset.union_subset z.old.2.1 z.fresh.2.1

private theorem glue_disjoint {α β : Type} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {f : α → Finset β} {i : α} {J : Finset β}
    (disj : (S : Set α).PairwiseDisjoint f) (rest : S.biUnion f = J \ f i) :
    (↑(insert i S) : Set α).PairwiseDisjoint f := by
  rw [Finset.coe_insert]
  apply disj.insert
  intro j hj _
  have sub := Finset.subset_biUnion_of_mem f (show j ∈ S from hj)
  rw [rest] at sub
  exact Finset.disjoint_sdiff.mono_right sub

/-- Reassemble the three partitions and lift each of the recursive
exchanges. Only the first exchange needs a reverse certificate. -/
theorem assemble (z : Instance G T o R X Y p P) (w : First G T R X Y p P A D)
    (h : Labels G D r) {S : Finset (Finset (Finset E) × Finset E)}
    (s : Grouping (project G r) (T.image r) R (X \ D) p (P \ A) S) :
    Grouping G T R X p P (insert (A,D) S) := by
  have ins : S.biUnion (fun g => edgeUnion g.1) = Y \ edgeUnion A :=
    s.inserted.trans (remaining_edges z.pieces w.subset)
  have fresh : (edgeUnion A).Nonempty := by
    obtain ⟨C, hc⟩ := w.someBlock
    exact (z.pieces.nonempty C (w.subset hc)).mono (Finset.subset_biUnion_of_mem id hc)
  have old : D.Nonempty := Finset.card_pos.mp (w.size.symm ▸ Finset.card_pos.mpr fresh)
  refine ⟨?_, ?_, ?_, glue_disjoint s.groupsDisjoint s.groups,
    glue_disjoint s.removedDisjoint s.removed, glue_disjoint s.insertedDisjoint ins,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.biUnion_insert, s.groups]
    exact Finset.union_sdiff_of_subset w.subset
  · rw [Finset.biUnion_insert, s.removed]
    exact Finset.union_sdiff_of_subset w.oldSubset
  · rw [Finset.biUnion_insert, ins, z.pieces.cover]
    exact Finset.union_sdiff_of_subset (new_subset z.pieces w.subset)
  · exact (Finset.forall_mem_insert _ _ _).mpr ⟨w.someBlock, s.someBlock⟩
  · exact (Finset.forall_mem_insert _ _ _).mpr ⟨old, s.oldNonempty⟩
  · exact (Finset.forall_mem_insert _ _ _).mpr ⟨fresh, s.newNonempty⟩
  · exact (Finset.forall_mem_insert _ _ _).mpr ⟨w.few, s.few⟩
  · exact (Finset.forall_mem_insert _ _ _).mpr ⟨w.size, s.size⟩
  · exact (Finset.forall_mem_insert _ _ _).mpr ⟨w.color, s.color⟩
  · refine (Finset.forall_mem_insert _ _ _).mpr ⟨w.forward, ?_⟩
    intro g hg
    have du := Finset.subset_biUnion_of_mem Prod.snd hg
    have ni := Finset.subset_biUnion_of_mem (fun j => edgeUnion j.1) hg
    rw [s.removed] at du
    rw [ins] at ni
    exact lift_exchange z w.oldSubset h du (ni.trans Finset.sdiff_subset) (s.forward g hg)

theorem empty (z : Instance G T o R X Y p ∅) : Grouping G T R X p ∅ ∅ := by
  have hy : Y = ∅ := by simpa [edgeUnion] using z.pieces.cover.symm
  have hx : X = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    have ends : ({(G.ends e).1, (G.ends e).2} : Finset V) ⊆ T :=
      (Finset.subset_biUnion_of_mem (fun i => {(G.ends i).1, (G.ends i).2}) he).trans z.old.2.1
    have conn := z.fresh.2.2 (G.ends e).1 (ends (by simp)) (G.ends e).2 (ends (by simp))
    rw [hy] at conn
    exact z.old.1 e he (reach_mono G (Finset.empty_subset _) conn)
  constructor <;> simp [hx, edgeUnion, Set.pairwiseDisjoint_empty]

end Contraction

/-- The local two-way lemma suffices uniformly for arbitrary edge and
vertex spaces. Recursion is on strict inclusion of the set of blocks. -/
theorem grouping_of_first {G : Network V E} {T : Finset V} {o : V} {R X Y : Finset E}
    {p : ℕ} {P : Finset (Finset E)}
    (choose : ∀ (H : Network V E) (T : Finset V) (o : V) (R X Y : Finset E)
      (P : Finset (Finset E)), Instance H T o R X Y p P → P.Nonempty →
        ∃ A D, First H T R X Y p P A D)
    (z : Instance G T o R X Y p P) : ∃ S, Grouping G T R X p P S := by
  induction P using Finset.strongInductionOn generalizing G T o X Y with
  | _ P ih =>
    by_cases hp : P.Nonempty
    · obtain ⟨A, D, w⟩ := choose G T o R X Y P z hp
      obtain ⟨r, h⟩ := Contraction.labels_exist G D
      obtain ⟨S, s⟩ := ih _ (Finset.sdiff_ssubset w.subset w.someBlock)
        (Contraction.residual z w h)
      exact ⟨_, Contraction.assemble z w h s⟩
    · have ep : P = ∅ := not_not.mp (mt Finset.nonempty_iff_ne_empty.mpr hp)
      subst P
      exact ⟨∅, Contraction.empty z⟩

end KSum.Balanced

/- Functions constant on selected edges and paths after cuts in a forest. -/
namespace KSum.Balanced.Switch
open Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Network V E}
variable {A B F : Finset E} {u v w : V} {e : E}

omit [DecidableEq V] in
theorem rev (h : Reach G A u v) : Reach G A v u := by
  induction h with
  | refl => exact .refl
  | tail _ t ih => exact G.compose (.tail .refl (G.adj_symm t)) ih

omit [DecidableEq E] in
theorem endpoints (he : e ∈ A) : (G.ends e).1 ∈ nodes G A ∧ (G.ends e).2 ∈ nodes G A :=
  ⟨Finset.mem_biUnion.mpr ⟨e,he,by simp⟩,Finset.mem_biUnion.mpr ⟨e,he,by simp⟩⟩

omit [DecidableEq E] in
theorem endpoint (he : e ∈ A) (h : G.ends e = (u,v) ∨ G.ends e = (v,u)) :
    u ∈ nodes G A ∧ v ∈ nodes G A := by
  have q := endpoints (G := G) he
  rcases h with h | h
  · rw [h] at q
    exact q
  · rw [h] at q
    exact q.symm

omit [DecidableEq E] in
theorem mono (h : A ⊆ B) : nodes G A ⊆ nodes G B := by
  intro x hx
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨a,h ha,hx⟩

omit [DecidableEq V] in
theorem along {x : V → ℤ} (h : Flat G B x) (sub : A ⊆ B)
    (p : Reach G A u v) : x u = x v := by
  induction p with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨a,ha,hw⟩ := edge
    have t := h a (sub (by simpa [active] using ha))
    apply ih.trans
    rcases hw with w|w <;> rw [w] at t
    · exact t
    · exact t.symm

omit [DecidableEq V] in
theorem avoid_one (hf : Forest G F) (hs : A ⊆ F)
    (p : Reach G A u v) (q : Reach G (F.erase e) u v) :
    Reach G (A.erase e) u v := by
  by_cases h : e ∈ A
  · have h' : Reach G (insert e (A.erase e)) u v := by rwa [Finset.insert_erase h]
    have inc := Finset.erase_subset_erase e hs
    rcases reach_insert_cases G h' with h₀ | ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact h₀
    · exact (hf e (hs h) (G.compose (reach_mono G inc (rev hu))
        (G.compose q (reach_mono G inc (rev hv))))).elim
    · exact (hf e (hs h) (G.compose (reach_mono G inc hv)
        (G.compose (rev q) (reach_mono G inc hu)))).elim
  · rwa [Finset.erase_eq_of_notMem h]

omit [DecidableEq V] in
theorem avoid (hf : Forest G F) (p : Reach G F u v)
    (clear : ∀ e ∈ A, Reach G (F.erase e) u v) : Reach G (F \ A) u v := by
  induction A using Finset.induction_on with
  | empty => simpa using p
  | @insert e A _ ih =>
    have old := ih (fun i hi => clear i (Finset.mem_insert_of_mem hi))
    have eq : F \ insert e A = (F \ A).erase e := by ext; simp; tauto
    rw [eq]
    exact avoid_one hf Finset.sdiff_subset old (clear e (Finset.mem_insert_self ..))

theorem boundary (B : Finset E) (p : Reach G F u v) :
    Reach G (F \ B) u v ∨ ∃ x ∈ nodes G B, Reach G (F \ B) x v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail a b _ edge ih =>
    obtain ⟨i,hi,h⟩ := edge
    by_cases hb : i ∈ B
    · exact Or.inr ⟨b,(endpoint hb h).2,.refl⟩
    have adj : G.Adj (active (F \ B)) a b :=
      ⟨i,by simpa [active,hb] using hi,h⟩
    rcases ih with q|⟨x,hx,q⟩
    · exact Or.inl (.tail q adj)
    · exact Or.inr ⟨x,hx,.tail q adj⟩

theorem outside (F C : Finset E) (o u : V)
    (ho : o ∈ nodes G C → u = o)
    (hp : Disjoint ((nodes G C).erase u) (nodes G (F \ C)))
    (p : Reach G F o v) (hv : v ∉ (nodes G C).erase u) :
    Reach G (F \ C) o v := by
  let f (a) := if a ∈ nodes G C then u else a
  have hs (x) (hx : x ∉ (nodes G C).erase u) : f x = x := by
    by_cases ha : x ∈ nodes G C
    · exact (ite_eq_left ha).trans (by by_contra h; exact hx (Finset.mem_erase.mpr ⟨Ne.symm h,ha⟩))
    · exact ite_eq_right ha
  have he : Reach G (F \ C) o (f v) := by
    clear hv
    induction p with
    | refl =>
      have eq : f o = o := by unfold f; split <;> first | apply ho; assumption | rfl
      rw [eq]
    | @tail a b _ edge ih =>
      obtain ⟨i,hi,h⟩ := edge
      by_cases hc : i ∈ C
      · obtain ⟨ha,hb⟩ := endpoint hc h
        simpa only [f,ite_eq_left ha,ite_eq_left hb] using ih
      · have hd : i ∈ F \ C := by simpa [active,hc] using hi
        obtain ⟨ha,hb⟩ := endpoint hd h
        rw [hs a (Finset.disjoint_right.mp hp ha)] at ih
        rw [hs b (Finset.disjoint_right.mp hp hb)]
        exact .tail ih ⟨i,by simp [active,hd],h⟩
  rwa [hs _ hv] at he

omit [DecidableEq V] in
theorem without (h : Reach G (F \ B) u v) (he : e ∈ B) :
    Reach G (F.erase e) u v := by
  apply reach_mono G _ h
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
  exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,h₁⟩

theorem two_top (d : Disjoint A B) (sa : A ⊆ F) (sb : B ⊆ F)
    (a : u ∈ nodes G A) (b : u ∈ nodes G B) (ca : block G A) (cb : block G B)
    (p : Reach G F u v) :
    Reach G (F \ A) u v ∨ Reach G (F \ B) u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail x y _ edge ih =>
    obtain ⟨i,hi,h⟩ := edge
    by_cases ia : i ∈ A
    · have inc : A ⊆ F \ B := fun j hj => Finset.mem_sdiff.mpr
        ⟨sa hj,Finset.disjoint_left.mp d hj⟩
      exact Or.inr (reach_mono G inc (ca u a y (endpoint ia h).2))
    by_cases ib : i ∈ B
    · have inc : B ⊆ F \ A := fun j hj => Finset.mem_sdiff.mpr
        ⟨sb hj,Finset.disjoint_right.mp d hj⟩
      exact Or.inl (reach_mono G inc (cb u b y (endpoint ib h).2))
    rcases ih with hl|hr
    · exact Or.inl (.tail hl ⟨i,by simpa [active,ia] using hi,h⟩)
    · exact Or.inr (.tail hr ⟨i,by simpa [active,ib] using hi,h⟩)

theorem size (hf : Forest G A) (ha : block G A) (hu : u ∈ nodes G A) :
    (nodes G A).card = A.card + 1 := by
  obtain ⟨k,hk,hc⟩ := forest_card_quota G A (nodes G A) hf (fun i hi => endpoints hi)
  have hq : Quota G A (nodes G A) 1 :=
    ⟨{u},⟨Finset.singleton_subset_iff.mpr hu,fun v hv => ⟨u,Finset.mem_singleton_self _,ha v hv u hu⟩,
      fun x hx y hy _ => (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm⟩,
      Finset.card_singleton _⟩
  have := quota_unique G hk hq
  omega


end KSum.Balanced.Switch

namespace KSum.Balanced.Switch
open Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Network V E}
  {o : V} {R X : Finset E}

def tips (G : Network V E) (o : V) (A : Finset E) := (nodes G A).erase o

theorem star_path (h : atRoot G o R X) {A : Finset E} (ha : A ⊆ X ∩ R)
    {v : V} (hv : v ∈ nodes G A) : Reach G A o v := by
  obtain ⟨e,he,hw⟩ := Finset.mem_biUnion.mp hv
  have step : Reach G A (G.ends e).1 (G.ends e).2 :=
    .tail .refl ⟨e,by simp [active,he],Or.inl (Prod.eta _)⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases h e (ha he) with hx|hx <;> rcases hw with rfl|rfl <;> rw [← hx]
  · exact step
  · exact rev step

theorem star_size (hf : Forest G X) (h : atRoot G o R X)
    {A : Finset E} (ha : A ⊆ X ∩ R) : (tips G o A).card = A.card := by
  by_cases hn : A.Nonempty
  · obtain ⟨e,he⟩ := hn
    have ho : o ∈ nodes G A := by
      rcases h e (ha he) with h₁|h₂
      · exact h₁ ▸ (endpoints (G := G) he).1
      · exact h₂ ▸ (endpoints (G := G) he).2
    have hb : block G A := fun _ hu _ hv =>
      G.compose (rev (star_path h ha hu)) (star_path h ha hv)
    rw [tips,Finset.card_erase_of_mem ho,
      size (hf.mono G (ha.trans Finset.inter_subset_left)) hb ho]
    omega
  · simp [tips,nodes,Finset.not_nonempty_iff_eq_empty.mp hn]

/-- Every nonroot tip belongs to just one old red edge. -/
theorem star_split (hf : Forest G X) (h : atRoot G o R X)
    {S : Finset V} (hs : S ⊆ tips G o (X ∩ R)) :
    ∃ D ⊆ X ∩ R, D.card = S.card ∧
      S ⊆ nodes G D ∧ tips G o (X ∩ R) \ S ⊆ nodes G ((X ∩ R) \ D) := by
  classical
  let D := (X ∩ R).filter fun i => (G.ends i).1 ∈ S ∨ (G.ends i).2 ∈ S
  have hd : D ⊆ X ∩ R := Finset.filter_subset _ _
  have hw (v) (hv : v ∈ S) : v ≠ o := (Finset.mem_erase.mp (hs hv)).1
  have heq : tips G o D = S := by
    ext v
    constructor
    · intro hv
      obtain ⟨ne,hv⟩ := Finset.mem_erase.mp hv
      obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.mp hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvi
      obtain ⟨hm,hS⟩ := Finset.mem_filter.mp hi
      rcases h i hm with ho|ho <;> rcases hvi with rfl|rfl <;>
        rcases hS with h₁|h₁ <;> first | exact h₁ | exact (ne ho).elim | exact (hw _ h₁ ho).elim
    · intro hv
      obtain ⟨ne,hv'⟩ := Finset.mem_erase.mp (hs hv)
      obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.mp hv'
      refine Finset.mem_erase.mpr ⟨ne,Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,?_⟩,hvi⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvi
      rcases hvi with rfl|rfl
      · exact Or.inl hv
      · exact Or.inr hv
  refine ⟨D,hd,(star_size hf h hd).symm.trans (congrArg Finset.card heq),
    heq ▸ Finset.erase_subset _ _,?_⟩
  intro v hv
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨ne,hv'⟩ := Finset.mem_erase.mp h₁
  obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.mp hv'
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,?_⟩,hvi⟩
  exact fun hD => h₂ (heq ▸ show v ∈ tips G o D from
    Finset.mem_erase.mpr ⟨ne, Finset.mem_biUnion.mpr ⟨i,hD,hvi⟩⟩)

end KSum.Balanced.Switch

namespace KSum.Balanced.Switch
open Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {T : Finset V} {o : V}
    {R X Y : Finset E} {p : ℕ} {P : Finset (Finset E)}

def marked (R : Finset E) (P : Finset (Finset E)) :=
  P.filter (fun C => red R C = 1)

theorem red_count (b : Pieces G R p Y P) {A : Finset (Finset E)} (ha : A ⊆ P) :
    red R (edgeUnion A) = (marked R A).card := by
  classical
  have hd : (A : Set (Finset E)).PairwiseDisjoint (fun C => C ∩ R) := by
    intro C hC D hD hne
    exact (b.disjoint (ha hC) (ha hD) hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have he : edgeUnion A ∩ R = A.biUnion (fun C => C ∩ R) := by
    ext e
    simp only [edgeUnion,Finset.mem_inter,Finset.mem_biUnion,id_eq]
    aesop
  rw [red,he,Finset.card_biUnion hd,marked,Finset.card_filter]
  refine Finset.sum_congr rfl fun C hc => ?_
  change red R C = _
  have := b.color C (ha hc)
  split <;> omega

theorem contained (b : Pieces G R p Y P) {C : Finset E} (hc : C ∈ P) : C ⊆ Y := by
  intro e he
  rw [← b.cover]
  exact Finset.mem_biUnion.mpr ⟨C,hc,he⟩

variable (z : Instance G T o R X Y p P)
include z

theorem is_top {D : Finset E} (hd : D ∈ P) (hr : red R D = 1) : o ∈ nodes G D := by
  obtain ⟨e,h⟩ := Finset.card_pos.mp (show 0 < (D ∩ R).card by change 0 < red R D; omega)
  obtain ⟨he,he'⟩ := Finset.mem_inter.mp h
  rcases z.newRed e (Finset.mem_inter.mpr ⟨contained z.pieces hd he,he'⟩) with a|a
  · exact a ▸ (endpoints (G := G) he).1
  · exact a ▸ (endpoints (G := G) he).2

theorem many {C : Finset E} (hc : C ∈ P) :
    (marked R (P.erase C)).card + red R C = (tips G o (X ∩ R)).card := by
  have he : (marked R P).card = (tips G o (X ∩ R)).card := by
    rw [← red_count z.pieces (Finset.Subset.refl _),z.pieces.cover,← z.same]
    exact (star_size z.old.1 z.oldRed Finset.Subset.rfl).symm
  rw [← he,marked,marked,Finset.filter_erase]
  have hm : C ∈ P.filter (fun D => red R D = 1) ↔ red R C = 1 := by simp [hc]
  by_cases hr : red R C = 1
  · rw [Finset.card_erase_of_mem (hm.mpr hr),hr]
    have := Finset.card_pos.mpr ⟨_,hm.mpr hr⟩
    omega
  · rw [Finset.erase_eq_of_notMem (mt hm.mp hr)]
    have := z.pieces.color C hc
    omega

/-- A vertex can obstruct at most one root block. Count obstructions
using the old red endpoints not transferred to the other tree. -/
theorem select_blocks {C : Finset E} (hc : C ∈ P) (W : Finset V)
    (hs : W ⊆ tips G o (X ∩ R)) (h : red R C ≤ W.card) :
    ∃ J ⊆ marked R (P.erase C), J.card + red R C = W.card ∧
      ∀ v ∈ tips G o (X ∩ R) \ W, Reach G (Y \ edgeUnion J) o v := by
  classical
  let Z := tips G o (X ∩ R)
  let Q := marked R (P.erase C)
  let bad (v : V) := Q.filter (fun D => ¬ Reach G (Y \ D) o v)
  have ht : Z ⊆ T := (Finset.erase_subset _ _).trans
    ((mono Finset.inter_subset_left).trans z.old.2.1)
  have data (D) (hD : D ∈ Q) : D ∈ P ∧ o ∈ nodes G D := by
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hD
    have hd := (Finset.mem_erase.mp ha).2
    exact ⟨hd,is_top z hd hb⟩
  have hb (v : V) (hv : v ∈ Z \ W) : (bad v).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro A hA B hB
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp hA
    obtain ⟨hc',hp⟩ := Finset.mem_filter.mp hB
    obtain ⟨hi,hi'⟩ := data A ha
    obtain ⟨hj,hj'⟩ := data B hc'
    by_contra he
    exact (two_top (G := G) (A := A) (B := B) (z.pieces.disjoint hi hj he)
      (contained z.pieces hi) (contained z.pieces hj) hi' hj'
      (z.pieces.connected _ hi) (z.pieces.connected _ hj)
      (z.fresh.2.2 o z.root v (ht (Finset.mem_sdiff.mp hv).1))).elim hn hp
  have limit : ((Z \ W).biUnion bad).card ≤ Z.card - W.card := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_sdiff_of_subset hs]
  have avail : W.card-red R C ≤ (Q \ (Z \ W).biUnion bad).card := by
    have h0 : Q.card + red R C = Z.card := many z hc
    have h1 := Finset.le_card_sdiff ((Z \ W).biUnion bad) Q
    have h2 : W.card ≤ Z.card := Finset.card_le_card hs
    omega
  obtain ⟨J,sub,sz⟩ := Finset.exists_subset_card_eq avail
  refine ⟨J,sub.trans Finset.sdiff_subset,by omega,?_⟩
  intro v hv
  refine avoid z.fresh.1 (z.fresh.2.2 _ z.root _ (ht (Finset.mem_sdiff.mp hv).1)) ?_
  intro e he
  obtain ⟨D,hd,hD⟩ := Finset.mem_biUnion.mp he
  obtain ⟨hm,hno⟩ := Finset.mem_sdiff.mp (sub hd)
  have hx : Reach G (Y \ D) o v :=
    Classical.byContradiction fun hn => hno (Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨hm,hn⟩⟩)
  exact without hx hD

theorem supply {C : Finset E} (hc : C ∈ P) {W : Finset V}
    (hs : W ⊆ tips G o (X ∩ R)) (h : red R C ≤ W.card) :
    ∃ J : Finset (Finset E), J ⊆ P.erase C ∧ J.card ≤ W.card ∧
      red R (edgeUnion (insert C J)) = W.card ∧
      (∀ v ∈ tips G o (X ∩ R) \ W, Reach G (Y \ edgeUnion J) o v) ∧
      (∀ v ∈ nodes G (edgeUnion J), Reach G (edgeUnion J) o v) := by
  obtain ⟨J,hj,hcJ,hav⟩ := select_blocks z hc W hs h
  have sub : J ⊆ P.erase C := hj.trans (Finset.filter_subset _ _)
  refine ⟨J,sub,by omega,?_,hav,?_⟩
  · have eq : marked R J = J :=
      Finset.filter_true_of_mem fun D hD => (Finset.mem_filter.mp (hj hD)).2
    have hn : C ∉ J := fun hC => (Finset.mem_erase.mp (sub hC)).1 rfl
    have main : insert C J ⊆ P := Finset.insert_subset_iff.mpr
      ⟨hc,sub.trans (Finset.erase_subset _ _)⟩
    rw [red_count z.pieces main,marked,Finset.filter_insert]
    change (if red R C = 1 then insert C (marked R J) else marked R J).card = W.card
    rw [eq]
    have bound := z.pieces.color C hc
    split
    · rw [Finset.card_insert_of_notMem hn]
      omega
    · omega
  · intro v hv
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨D,hD,hi⟩ := Finset.mem_biUnion.mp hi
    have hm := (Finset.mem_erase.mp (sub hD)).2
    have ht := is_top z hm (Finset.mem_filter.mp (hj hD)).2
    exact reach_mono G (fun e he => Finset.mem_biUnion.mpr ⟨D,hD,he⟩)
      (z.pieces.connected D hm o ht v (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩))

theorem old_label {v : V} (hv : v ∈ T) :
    ∃ a, (a = o ∨ a ∈ tips G o (X ∩ R)) ∧ Reach G (X \ R) a v ∧ (v = o → a = o) := by
  by_cases he : v = o
  · subst v
    exact ⟨o,.inl rfl,.refl,fun _ => rfl⟩
  have ha : X \ (X ∩ R) = X \ R := by ext; simp
  have h := boundary (X ∩ R) (z.old.2.2 o z.root v hv)
  rw [ha] at h
  rcases h with h|⟨a,hm,h⟩
  · exact ⟨o,.inl rfl,h,fun _ => rfl⟩
  · exact ⟨a,or_iff_not_imp_left.mpr fun n => Finset.mem_erase.mpr ⟨n,hm⟩,
      h,fun eq => (he eq).elim⟩


end KSum.Balanced.Switch

/-!
# A pendant block in a tree of blocks

Count the nonroot vertices shared by several blocks. There are at most as
many as there are nontop blocks. If the latter are nonempty and each has
at least two shared vertices, their union has at most as many vertices as
edges, contradicting acyclicity. This avoids choosing an orientation or
a depth function.
-/

namespace KSum.Balanced
open Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {T : Finset V} {o : V} {R X Y : Finset E}
    {p : ℕ} {P : Finset (Finset E)}

namespace Pendant

omit [DecidableEq E] in
private theorem ends {A : Finset E} {e : E} (he : e ∈ A) :
    (G.ends e).1 ∈ nodes G A ∧ (G.ends e).2 ∈ nodes G A :=
  ⟨Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩⟩

private theorem connected_count {A : Finset E}
    (ht : Tree G T A) (ho : o ∈ T) : T.card = A.card + 1 := by
  obtain ⟨r, hr, hs⟩ := forest_card_quota G A T ht.1
    (fun _ he => ⟨ht.2.1 (ends he).1, ht.2.1 (ends he).2⟩)
  have h1 : Quota G A T 1 := by
    refine ⟨{o}, ⟨Finset.singleton_subset_iff.mpr ho,
      fun v hv => ⟨o, Finset.mem_singleton_self o, ht.2.2 v hv o ho⟩, ?_⟩, by simp⟩
    intro a ha b hb _
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  have := quota_unique G hr h1
  omega

private theorem forest_strict {A : Finset E} (hf : Forest G A)
    (hne : A.Nonempty) : A.card < (nodes G A).card := by
  obtain ⟨r, ⟨D, hd, hc⟩, hs⟩ :=
    forest_card_quota G A (nodes G A) hf (fun _ he => ends he)
  obtain ⟨e, he⟩ := hne
  obtain ⟨v, hv, _⟩ := hd.covers _ (ends he).1
  have : 0 < D.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

private theorem sub_edges (z : Instance G T o R X Y p P)
    {C : Finset E} (hc : C ∈ P) : C ⊆ Y := by
  rw [← z.pieces.cover]
  exact fun _ he => Finset.mem_biUnion.mpr ⟨C, hc, he⟩

private theorem sub_nodes (z : Instance G T o R X Y p P)
    {C : Finset E} (hc : C ∈ P) : nodes G C ⊆ T := by
  intro v hv
  obtain ⟨e, he, h⟩ := Finset.mem_biUnion.mp hv
  exact z.fresh.2.1 (Finset.mem_biUnion.mpr ⟨e, sub_edges z hc he, h⟩)

private theorem block_count (z : Instance G T o R X Y p P)
    {C : Finset E} (hc : C ∈ P) : (nodes G C).card = C.card + 1 := by
  obtain ⟨e, he⟩ := z.pieces.nonempty C hc
  exact connected_count (G := G) (A := C)
    ⟨z.fresh.1.mono G (sub_edges z hc), Finset.Subset.refl _, z.pieces.connected C hc⟩
    (ends he).1

private theorem occurs (z : Instance G T o R X Y p P)
    {v : V} (hv : v ∈ T.erase o) : ∃ C ∈ P, v ∈ nodes G C := by
  obtain ⟨hne, hT⟩ := Finset.mem_erase.mp hv
  obtain ⟨u, e, he, heq⟩ :=
    ((G.incident (z.fresh.2.2 v hT o z.root)).resolve_left hne).1
  have hey : e ∈ Y := by simpa [active] using he
  rw [← z.pieces.cover] at hey
  obtain ⟨C, hc, hec⟩ := Finset.mem_biUnion.mp hey
  refine ⟨C, hc, Finset.mem_biUnion.mpr ⟨e, hec, ?_⟩⟩
  rcases heq with h | h <;> simp [h]

private def lower (G : Network V E) (o : V) (P : Finset (Finset E)) :=
  P.filter (fun C => o ∉ nodes G C)

private def shared (G : Network V E) (T : Finset V) (o : V) (P : Finset (Finset E)) :=
  (T.erase o).filter (fun v => 1 < (P.filter (fun C => v ∈ nodes G C)).card)

private theorem overlap (z : Instance G T o R X Y p P)
    {C : Finset E} (hc : C ∈ P) {v : V} (hvo : v ≠ o)
    (hv : v ∈ nodes G C) (hout : v ∈ nodes G (Y \ C)) : v ∈ shared G T o P := by
  obtain ⟨e, he, h⟩ := Finset.mem_biUnion.mp hout
  obtain ⟨hey, hec⟩ := Finset.mem_sdiff.mp he
  rw [← z.pieces.cover] at hey
  obtain ⟨D, hd, hed⟩ := Finset.mem_biUnion.mp hey
  have hdc : D ≠ C := by rintro rfl; exact hec hed
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvo, sub_nodes z hc hv⟩,
    Finset.one_lt_card.mpr ⟨D, Finset.mem_filter.mpr ⟨hd,
      Finset.mem_biUnion.mpr ⟨e, hed, h⟩⟩, C, Finset.mem_filter.mpr ⟨hc, hv⟩, hdc⟩⟩

private theorem sum_count {ι : Type} (S : Finset ι) (f : ι → Prop)
    [DecidablePred f] :
    (∑ x ∈ S, if f x then 1 else 0) = (S.filter f).card := by
  simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) f S)

private theorem shared_le (z : Instance G T o R X Y p P) :
    (shared G T o P).card ≤ (lower G o P).card := by
  let U := T.erase o
  have h₁ : U.card + (shared G T o P).card ≤
      ∑ v ∈ U, ∑ C ∈ P, if v ∈ nodes G C then 1 else 0 := by
    change U.card + (U.filter _).card ≤ _
    rw [← sum_count]
    have hone : U.card = ∑ _v ∈ U, (1 : ℕ) := by simp
    rw [hone, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro v hv
    rw [sum_count]
    obtain ⟨C, hc, hcv⟩ := occurs z hv
    have hpos : 0 < (P.filter (fun D => v ∈ nodes G D)).card :=
      Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hc, hcv⟩⟩
    split <;> omega
  have h₂ : ∀ C ∈ P, (∑ v ∈ U, if v ∈ nodes G C then 1 else 0) =
      C.card + (if o ∉ nodes G C then 1 else 0) := by
    intro C hc
    have eq : U.filter (fun v => v ∈ nodes G C) = (nodes G C).erase o := by
      ext v
      simp only [U, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, sub_nodes z hc h.2⟩, h.2⟩⟩
    rw [sum_count, eq]
    have hcard := block_count z hc
    by_cases ho : o ∈ nodes G C
    · rw [Finset.card_erase_of_mem ho, ite_eq_right (not_not.mpr ho)]
      omega
    · rw [Finset.erase_eq_of_notMem ho, ite_eq_left ho, hcard]
  have hy : (∑ C ∈ P, C.card) = Y.card := by
    rw [← z.pieces.cover]
    exact (Finset.card_biUnion z.pieces.disjoint).symm
  have hu : U.card = Y.card := by
    rw [show U = T.erase o from rfl, Finset.card_erase_of_mem z.root,
      connected_count z.fresh z.root, Nat.add_sub_cancel]
  rw [Finset.sum_comm, Finset.sum_congr rfl h₂, Finset.sum_add_distrib, hy, sum_count, hu] at h₁
  exact Nat.le_of_add_le_add_left h₁

/-- A union of nontop blocks cannot always have two or more attachment
vertices per block. The extra unit in the strict bound comes from any
nonempty component of the corresponding subforest. -/
private theorem sparse_lower (z : Instance G T o R X Y p P)
    (hn : (lower G o P).Nonempty) :
    ∃ C ∈ lower G o P, (nodes G C ∩ shared G T o P).card ≤ 1 := by
  let N := lower G o P
  let H := shared G T o P
  have hNP : N ⊆ P := Finset.filter_subset _ _
  have hNY : edgeUnion N ⊆ Y := by
    intro e he
    obtain ⟨C, hc, hec⟩ := Finset.mem_biUnion.mp he
    exact sub_edges z (hNP hc) hec
  have hn' : (edgeUnion N).Nonempty := by
    obtain ⟨C, hc⟩ := hn
    obtain ⟨e, he⟩ := z.pieces.nonempty C (hNP hc)
    exact ⟨e, Finset.mem_biUnion.mpr ⟨C, hc, he⟩⟩
  have hforest := forest_strict (z.fresh.1.mono G hNY) hn'
  by_contra hall
  have hsum : (∑ C ∈ N, (nodes G C \ H).card) + N.card ≤ (edgeUnion N).card := by
    have he : (edgeUnion N).card = ∑ C ∈ N, C.card :=
      Finset.card_biUnion (z.pieces.disjoint.subset (fun _ h => hNP h))
    have hone : N.card = ∑ _C ∈ N, (1 : ℕ) := by simp
    rw [he, hone, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro C hc
    have hbig : ¬ (nodes G C ∩ H).card ≤ 1 := fun h => hall ⟨C, hc, h⟩
    have hcount := block_count z (hNP hc)
    have hsplit := Finset.card_sdiff_add_card_inter (nodes G C) H
    omega
  have hsub : nodes G (edgeUnion N) ⊆ N.biUnion (fun C => nodes G C \ H) ∪ H := by
    intro v hv
    by_cases h : v ∈ H
    · exact Finset.mem_union_right _ h
    obtain ⟨e, he, hv'⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨C, hc, hec⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, hc,
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, hec, hv'⟩, h⟩⟩)
  exact (not_le_of_gt hforest) (calc
    (nodes G (edgeUnion N)).card ≤ (N.biUnion (fun C => nodes G C \ H) ∪ H).card :=
      Finset.card_le_card hsub
    _ ≤ (N.biUnion (fun C => nodes G C \ H)).card + H.card := Finset.card_union_le _ _
    _ ≤ (∑ C ∈ N, (nodes G C \ H).card) + N.card :=
      Nat.add_le_add Finset.card_biUnion_le (shared_le z)
    _ ≤ (edgeUnion N).card := hsum)

private theorem no_red_lower (z : Instance G T o R X Y p P)
    {C : Finset E} (hc : C ∈ P) (hn : o ∉ nodes G C) : red R C = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  obtain ⟨hec, her⟩ := Finset.mem_inter.mp he
  apply hn
  rcases z.newRed e (Finset.mem_inter.mpr ⟨sub_edges z hc hec, her⟩) with h | h
  · exact h ▸ (ends (G := G) hec).1
  · exact h ▸ (ends (G := G) hec).2

private theorem root_choice (z : Instance G T o R X Y p P) (hp : P.Nonempty) :
    ∃ C ∈ P, red R C ≤ (nodes G (X ∩ R) ∩ (nodes G C).erase o).card := by
  by_cases h : (X ∩ R).Nonempty
  · have hbig : 1 < (nodes G (X ∩ R)).card :=
      lt_of_le_of_lt h.card_pos (forest_strict (z.old.1.mono G Finset.inter_subset_left) h)
    obtain ⟨v, hv, hvo⟩ : ∃ v ∈ nodes G (X ∩ R), v ≠ o := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hbig
      by_cases hxo : x = o
      · exact ⟨y, hy, fun hyo => hxy (hxo.trans hyo.symm)⟩
      · exact ⟨x, hx, hxo⟩
    have hvt : v ∈ T := by
      obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
      exact z.old.2.1 (Finset.mem_biUnion.mpr ⟨e, (Finset.mem_inter.mp he).1, hve⟩)
    obtain ⟨C, hc, hvc⟩ := occurs z (Finset.mem_erase.mpr ⟨hvo, hvt⟩)
    exact ⟨C, hc, le_trans (z.pieces.color C hc) (Finset.card_pos.mpr
      ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_erase.mpr ⟨hvo, hvc⟩⟩⟩)⟩
  · obtain ⟨C, hc⟩ := hp
    have hzero : red R Y = 0 := z.same.symm.trans
      (Nat.eq_zero_of_not_pos (fun hpos => h (Finset.card_pos.mp hpos)))
    have hle : red R C ≤ red R Y :=
      Finset.card_le_card (Finset.inter_subset_inter (sub_edges z hc) (Finset.Subset.refl _))
    exact ⟨C, hc, by omega⟩

private theorem pick {S H : Finset V} (hs : S.Nonempty) (hh : (S ∩ H).card ≤ 1) :
    ∃ u ∈ S, ∀ v ∈ S, v ∈ H → v = u := by
  by_cases h : (S ∩ H).Nonempty
  · obtain ⟨u, hu⟩ := h
    exact ⟨u, (Finset.mem_inter.mp hu).1, fun v hv hv' =>
      Finset.card_le_one.mp hh v (Finset.mem_inter.mpr ⟨hv, hv'⟩) u hu⟩
  · obtain ⟨u, hu⟩ := hs
    exact ⟨u, hu, fun v hv hv' => False.elim (h ⟨v, Finset.mem_inter.mpr ⟨hv, hv'⟩⟩)⟩

end Pendant

open Pendant in
/-- A block meets the remainder in at most one vertex. For a chosen top
block that vertex can be the root. If the block is red, at least one old
red endpoint lies in the part remaining after removal of that vertex. -/
theorem pendant (z : Instance G T o R X Y p P) (hp : P.Nonempty) :
    ∃ C ∈ P, ∃ u ∈ nodes G C, (o ∈ nodes G C → u = o) ∧
      Disjoint ((nodes G C).erase u) (nodes G (Y \ C)) ∧
      red R C ≤ (nodes G (X ∩ R) ∩ (nodes G C).erase u).card := by
  by_cases h : (Pendant.lower G o P).Nonempty
  · obtain ⟨C, hc, hsmall⟩ := sparse_lower z h
    obtain ⟨hc', ho⟩ := Finset.mem_filter.mp hc
    obtain ⟨e, he⟩ := z.pieces.nonempty C hc'
    obtain ⟨u, hu, hu'⟩ := pick ⟨_, (ends he).1⟩ hsmall
    refine ⟨C, hc', u, hu, fun hroot => (ho hroot).elim, Finset.disjoint_left.mpr ?_,
      by rw [no_red_lower z hc' ho]; exact Nat.zero_le _⟩
    intro v hv hout
    obtain ⟨hne, hvc⟩ := Finset.mem_erase.mp hv
    have hvo : v ≠ o := by rintro rfl; exact ho hvc
    exact hne (hu' v hvc (overlap z hc' hvo hvc hout))
  · obtain ⟨C, hc, hc'⟩ := root_choice z hp
    have ho : o ∈ nodes G C := by
      by_contra hno
      exact h ⟨C, Finset.mem_filter.mpr ⟨hc, hno⟩⟩
    refine ⟨C, hc, o, ho, fun _ => rfl, Finset.disjoint_left.mpr ?_, hc'⟩
    intro v hv hout
    obtain ⟨hne, hvc⟩ := Finset.mem_erase.mp hv
    exact h (Finset.card_pos.mp (lt_of_lt_of_le
      (Finset.card_pos.mpr ⟨v, overlap z hc hne hvc hout⟩) (shared_le z)))

end KSum.Balanced

/-!
# Splitting flexible edges by integer potentials

A flexible edge tests the sum of two potentials. If both assignments failed,
integer linear combination would violate the original rigidity condition.
After all assignments, indicators of connected components test each side.
-/

namespace KSum.Balanced
open Physical

section

variable {V E : Type} [DecidableEq E]
variable {G : Network V E} {T : Finset V} {o : V}
variable {L H B : Finset E}

/-- Give one edge to one of the two fixed sides, preserving rigidity. -/
private theorem rigid_step {e : E} (hp : (G.ends e).1 ∈ T) (hq : (G.ends e).2 ∈ T)
    (hr : Rigid G T o L H (insert e B)) :
    Rigid G T o (insert e L) H B ∨ Rigid G T o L (insert e H) B := by
  by_cases hl : Rigid G T o (insert e L) H B
  · exact Or.inl hl
  right
  by_contra hh
  simp only [Rigid, not_forall] at hl hh
  obtain ⟨x,y,hx,hy,hL,hH,hB,w,hw,hbad⟩ := hl
  obtain ⟨u,v,hu,hv,hL',hH',hB',w',hw',hbad'⟩ := hh
  have hxe := hL e (Finset.mem_insert_self ..)
  have hve := hH' e (Finset.mem_insert_self ..)
  let a := y (G.ends e).1 - y (G.ends e).2
  let b := u (G.ends e).1 - u (G.ends e).2
  have hna : a ≠ 0 := by
    intro hz
    have hye : y (G.ends e).1 = y (G.ends e).2 := sub_eq_zero.mp hz
    apply hbad
    refine hr x y hx hy (fun i hi => hL i (Finset.mem_insert_of_mem hi)) hH ?_ w hw
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact congrArg₂ (· + ·) hxe hye
    · exact hB i hi
  have hnb : b ≠ 0 := by
    intro hz
    have hue : u (G.ends e).1 = u (G.ends e).2 := sub_eq_zero.mp hz
    apply hbad'
    refine hr u v hu hv hL' (fun i hi => hH' i (Finset.mem_insert_of_mem hi)) ?_ w' hw'
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact congrArg₂ (· + ·) hue hve
    · exact hB' i hi
  have hzero := hr (fun t => b * x t - a * u t) (fun t => b * y t - a * v t)
    (by simp [hx, hu]) (by simp [hy, hv])
    (fun i hi => by dsimp only; rw [hL i (Finset.mem_insert_of_mem hi), hL' i hi])
    (fun i hi => by dsimp only; rw [hH i hi, hH' i (Finset.mem_insert_of_mem hi)])
    (by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [a, b, hxe, hve]
        ring
      · have h₁ := hB i hi
        have h₂ := hB' i hi
        dsimp only at h₁ h₂
        calc
          _ = b * (x (G.ends i).1 + y (G.ends i).1) -
              a * (u (G.ends i).1 + v (G.ends i).1) := by ring
          _ = b * (x (G.ends i).2 + y (G.ends i).2) -
              a * (u (G.ends i).2 + v (G.ends i).2) := by rw [h₁, h₂]
          _ = _ := by ring)
  have hz₁ := (hzero _ hp).1
  have hz₂ := (hzero _ hq).1
  rw [hxe] at hz₁
  apply mul_ne_zero hna hnb
  dsimp only [b]
  rw [mul_sub]
  exact sub_eq_zero.mpr ((sub_eq_zero.mp hz₁).symm.trans (sub_eq_zero.mp hz₂))

/-- Return the flexible IDs assigned to the second side. -/
private theorem rigid_split
    (hb : ∀ e ∈ B, (G.ends e).1 ∈ T ∧ (G.ends e).2 ∈ T)
    (hr : Rigid G T o L H B) :
    ∃ D ⊆ B, Rigid G T o (L ∪ (B \ D)) (H ∪ D) ∅ := by
  induction B using Finset.induction_on generalizing L H with
  | empty => exact ⟨∅, Finset.Subset.rfl, by simpa using hr⟩
  | @insert e B he ih =>
    obtain ⟨hp,hq⟩ := hb e (Finset.mem_insert_self ..)
    have hb' : ∀ i ∈ B, (G.ends i).1 ∈ T ∧ (G.ends i).2 ∈ T :=
      fun i hi => hb i (Finset.mem_insert_of_mem hi)
    rcases rigid_step hp hq hr with hl | hh
    · obtain ⟨D,hs,h⟩ := ih hb' hl
      refine ⟨D, hs.trans (Finset.subset_insert ..), ?_⟩
      have hn : e ∉ D := fun hd => he (hs hd)
      rw [Finset.insert_sdiff_of_notMem _ hn, Finset.union_insert]
      rwa [Finset.insert_union] at h
    · obtain ⟨D,hs,h⟩ := ih hb' hh
      refine ⟨insert e D, Finset.insert_subset_insert _ hs, ?_⟩
      have hd : insert e B \ insert e D = B \ D := by
        rw [Finset.insert_sdiff_insert]
        ext i
        by_cases hi : i = e
        · simp [hi, he]
        · simp [hi]
      rw [hd, Finset.union_insert]
      rwa [Finset.insert_union] at h

/-- Subtracting the value at the root normalizes each component indicator. -/
private theorem spans_of_flat_trivial
    (hf : ∀ x : V → ℤ, x o = 0 → Flat G L x → ∀ t ∈ T, x t = 0) :
    spans G L T := by
  classical
  intro u hu v hv
  let x (w : V) : ℤ := if Reach G L u w then 1 else 0
  have hflat : Flat G L (fun w => x w - x o) := by
    intro i hi
    have hstep : G.Adj (active L) (G.ends i).1 (G.ends i).2 :=
      ⟨i, by simp [active, hi], Or.inl rfl⟩
    have hiff : Reach G L u (G.ends i).1 ↔ Reach G L u (G.ends i).2 :=
      ⟨fun h => h.tail hstep, fun h => h.tail (G.adj_symm hstep)⟩
    simp only [x, hiff]
  have h := hf _ (sub_self _) hflat
  have heq : x u = x v := (sub_eq_zero.mp (h u hu)).trans (sub_eq_zero.mp (h v hv)).symm
  by_contra hn
  have hrefl : Reach G L u u := .refl
  simp [x, hrefl, hn] at heq

private theorem split_spans (hr : Rigid G T o L H ∅) : spans G L T ∧ spans G H T := by
  have hf (x : V → ℤ) : Flat G ∅ x := fun i hi => (Finset.notMem_empty i hi).elim
  constructor
  · apply spans_of_flat_trivial (o := o)
    intro x hx hl t ht
    exact (hr x (fun _ => 0) hx rfl hl (fun _ _ => rfl) (hf _) t ht).1
  · apply spans_of_flat_trivial (o := o)
    intro y hy hh t ht
    exact (hr (fun _ => 0) y rfl hy (fun _ _ => rfl) hh (hf _) t ht).2

private theorem quota_of_spans (ho : o ∈ T) (hl : spans G L T) : Quota G L T 1 := by
  refine ⟨{o}, ⟨Finset.singleton_subset_iff.mpr ho, ?_, ?_⟩, Finset.card_singleton _⟩
  · exact fun t ht => ⟨o, Finset.mem_singleton_self _, hl _ ht _ ho⟩
  · intro a ha b hb _
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm

variable [DecidableEq V]

omit [DecidableEq E] in
private theorem ends_of_nodes (h : nodes G L ⊆ T) :
    ∀ e ∈ L, (G.ends e).1 ∈ T ∧ (G.ends e).2 ∈ T := by
  intro e he
  exact ⟨h (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩),
    h (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)⟩

private theorem size_of_tree (ho : o ∈ T) (h : Tree G T L) : L.card = T.card - 1 := by
  obtain ⟨r, hr, hc⟩ := forest_card_quota G L T h.1 (ends_of_nodes h.2.1)
  have he := quota_unique G hr (quota_of_spans ho h.2.2)
  omega

private theorem span_count (ho : o ∈ T) (hn : nodes G L ⊆ T) (hs : spans G L T) :
    T.card - 1 ≤ L.card ∧ (L.card = T.card - 1 → Tree G T L) := by
  have ht : 1 ≤ T.card := Finset.card_pos.mpr ⟨o, ho⟩
  obtain ⟨F, hf, hforest, hc⟩ :=
    forest_trim_rank G (ends_of_nodes hn) (le_refl 1) ht (quota_of_spans ho hs)
  refine ⟨hc ▸ Finset.card_le_card hf, fun h => ⟨?_, hn, hs⟩⟩
  have he : F = L := Finset.eq_of_subset_of_card_le hf (h.trans hc.symm).le
  exact he ▸ hforest

/-- A connected replacement cannot remove more IDs than it adds.
Equal cardinality gives a tree. -/
private theorem exchange_count {X Y I D : Finset E} (ho : o ∈ T)
    (hx : Tree G T X) (hy : Tree G T Y) (ha : Disjoint X Y)
    (hd : D ⊆ X) (hi : I ⊆ Y) (hs : spans G ((X \ D) ∪ I) T) :
    D.card ≤ I.card ∧ (D.card = I.card → LeftTree G T X D I) := by
  have hn : nodes G ((X \ D) ∪ I) ⊆ T := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    rcases Finset.mem_union.mp he with he | he
    · exact hx.2.1 (Finset.mem_biUnion.mpr ⟨e, (Finset.mem_sdiff.mp he).1, hve⟩)
    · exact hy.2.1 (Finset.mem_biUnion.mpr ⟨e, hi he, hve⟩)
  have hdis : Disjoint (X \ D) I :=
    Finset.disjoint_left.mpr fun _ he h =>
      Finset.disjoint_left.mp ha (Finset.mem_sdiff.mp he).1 (hi h)
  have hc : ((X \ D) ∪ I).card = X.card - D.card + I.card := by
    rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset hd]
  obtain ⟨hl,tree⟩ := span_count ho hn hs
  have hsize := size_of_tree ho hx
  have hle := Finset.card_le_card hd
  exact ⟨by omega, fun _ => tree (by omega)⟩

end

/-- From a rigid preassignment of the red IDs, distribute the remaining
old blue IDs so that both exchanges are trees. -/
theorem split_first {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {T : Finset V} {o : V} {R X Y : Finset E} {p : ℕ}
    {P A : Finset (Finset E)} {D0 : Finset E}
    (z : Instance G T o R X Y p P) (ha : A.Nonempty) (hs : A ⊆ P)
    (hf : A.card ≤ p + 1) (hd : D0 ⊆ X ∩ R) (hc : D0.card = red R (edgeUnion A))
    (hr : Rigid G T o (edgeUnion A ∪ ((X ∩ R) \ D0)) ((Y \ edgeUnion A) ∪ D0) (X \ R)) :
    ∃ D, First G T R X Y p P A D := by
  have hi : edgeUnion A ⊆ Y := by
    rw [← z.pieces.cover]
    exact Finset.biUnion_subset_biUnion_of_subset_left id hs
  obtain ⟨D1,hb,h⟩ := rigid_split
    (fun e he => ends_of_nodes z.old.2.1 e (Finset.mem_sdiff.mp he).1) hr
  have hdx : D0 ∪ D1 ⊆ X :=
    Finset.union_subset (hd.trans Finset.inter_subset_left) (hb.trans Finset.sdiff_subset)
  have hred : (D0 ∪ D1) ∩ R = D0 := by
    ext e
    by_cases he : e ∈ R
    · have hn : e ∉ D1 := fun h => (Finset.mem_sdiff.mp (hb h)).2 he
      simp [he, hn]
    · have hn : e ∉ D0 := fun h => he (Finset.mem_inter.mp (hd h)).2
      simp [he, hn]
  have hcomp : ((X ∩ R) \ D0) ∪ ((X \ R) \ D1) = X \ (D0 ∪ D1) := by
    ext e
    by_cases he : e ∈ R
    · have hn : e ∉ D1 := fun h => (Finset.mem_sdiff.mp (hb h)).2 he
      simp [he, hn]
    · have hn : e ∉ D0 := fun h => he (Finset.mem_inter.mp (hd h)).2
      simp [he, hn]
  obtain ⟨hl,hh⟩ := split_spans h
  rw [Finset.union_assoc, hcomp, Finset.union_comm] at hl
  rw [Finset.union_assoc] at hh
  obtain ⟨hle,forward⟩ := exchange_count z.root z.old z.fresh z.apart hdx hi hl
  obtain ⟨hge,backward⟩ := exchange_count z.root z.fresh z.old z.apart.symm hi hdx hh
  have heq := Nat.le_antisymm hle hge
  exact ⟨D0 ∪ D1, ha, hs, hf, hdx, heq, by unfold red; rw [hred]; exact hc,
    forward heq, backward heq.symm⟩

end KSum.Balanced

namespace KSum.Balanced
open Physical
namespace Switch

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {T : Finset V} {o : V}
    {R X Y C H D : Finset E} {p : ℕ} {P : Finset (Finset E)}

omit [DecidableEq V] in
theorem intersection (hf : Forest G Y) (u v : V)
    (a : Reach G (Y \ C) u v) (b : Reach G (Y \ H) u v) :
    Reach G (Y \ (C ∪ H)) u v := by
  apply avoid hf (reach_mono G Finset.sdiff_subset a)
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact without a h
  · exact without b h

theorem rigid (z : Instance G T o R X Y p P)
    (hC : C ∈ P) (u a : V) (hu : u ∈ nodes G C)
    (ho : o ∈ nodes G C → u = o)
    (hp : Disjoint ((nodes G C).erase u) (nodes G (Y \ C)))
    (ha : a = o ∨ a ∈ tips G o (X ∩ R))
    (path : Reach G (X \ R) a u)
    (hd : D ⊆ X ∩ R)
    (W : Finset V)
    (hW : W = ((tips G o (X ∩ R)) ∩ (nodes G C).erase u).erase a)
    (left : W ⊆ nodes G D)
    (right : tips G o (X ∩ R) \ W ⊆ nodes G ((X ∩ R) \ D))
    (hH : H ⊆ Y \ C)
    (hits : ∀ v ∈ tips G o (X ∩ R) \ W, Reach G (Y \ H) o v)
    (top : ∀ v ∈ nodes G H, Reach G H o v) :
    Rigid G T o ((C ∪ H) ∪ ((X ∩ R) \ D)) ((Y \ (C ∪ H)) ∪ D) (X \ R) := by
  intro x y xo yo hx hy blue
  let Z := tips G o (X ∩ R)
  let U := (nodes G C).erase u
  let s := fun v => x v + y v
  have ht : nodes G C ⊆ T := (mono (contained z.pieces hC)).trans z.fresh.2.1
  have hZ : Z ⊆ T := (Finset.erase_subset _ _).trans
    ((mono Finset.inter_subset_left).trans z.old.2.1)
  have xC (v) (hv : v ∈ nodes G C) : x v = x u :=
    along hx (Finset.subset_union_left.trans Finset.subset_union_left)
      (z.pieces.connected _ hC v hv u hu)
  have xH (v) (hv : v ∈ nodes G H) : x v = 0 :=
    ((along hx (Finset.subset_union_right.trans Finset.subset_union_left) (top v hv)).symm).trans xo
  have xOld (v) (hv : v ∈ Z \ W) : x v = 0 :=
    (along hx Finset.subset_union_right
      (star_path z.oldRed Finset.sdiff_subset (right hv))).symm.trans xo
  have yOld (v) (hv : v ∈ W) : y v = 0 :=
    (along hy Finset.subset_union_right (star_path z.oldRed hd (left hv))).symm.trans yo
  have yClear (v) (p₁ : Reach G (Y \ C) o v) (p₂ : Reach G (Y \ H) o v) :
      y v = 0 :=
    (along hy Finset.subset_union_left (intersection z.fresh.1 o v p₁ p₂)).symm.trans yo
  have uncut (v) (hv : v ∈ T) (hout : v ∉ U) : Reach G (Y \ C) o v :=
    outside Y C o u ho hp (z.fresh.2.2 _ z.root _ hv) hout
  have outOld (v) (hv : v ∈ Z) (hout : v ∉ U) : s v = 0 := by
    have hn : v ∉ W := by
      rw [hW]
      exact fun h => hout (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).2
    have h := Finset.mem_sdiff.mpr ⟨hv,hn⟩
    exact show x v + y v = 0 from by rw [xOld v h,yClear v (uncut v (hZ hv) hout) (hits v h),zero_add]
  have up : Reach G (Y \ C) o u :=
    uncut u (ht hu) (Finset.notMem_erase _ _)
  have link : s a = s u := along blue Finset.Subset.rfl path
  have so : s o = 0 := by simp [s,xo,yo]
  have su : s u = 0 := by
    rw [← link]
    rcases ha with rfl|hm
    · exact so
    by_cases haU : a ∈ U
    · have hr : a ∈ Z \ W := Finset.mem_sdiff.mpr ⟨hm,by rw [hW]; simp⟩
      have inc : C ⊆ Y \ H := by
        intro i hi
        exact Finset.mem_sdiff.mpr ⟨contained z.pieces hC hi,
          fun ih => (Finset.mem_sdiff.mp (hH ih)).2 hi⟩
      have hnode := (Finset.mem_erase.mp haU).2
      have reach := G.compose (hits a hr)
        (reach_mono G inc (z.pieces.connected C hC _ hnode _ hu))
      have xu := (xC a hnode).symm.trans (xOld a hr)
      rw [link]
      simp [s,xu,yClear u up reach]
    · exact outOld a hm haU
  have all (v) (hv : v ∈ T) : s v = 0 ∨ s v = x u := by
    obtain ⟨j,hj,step,_⟩ := old_label z hv
    have eq : s j = s v := along blue Finset.Subset.rfl step
    rw [← eq]
    rcases hj with rfl|hj
    · exact .inl so
    by_cases hin : j ∈ U
    · by_cases eq' : j = a
      · exact .inl (eq'.symm ▸ link.trans su)
      have hw : j ∈ W := hW.symm ▸ Finset.mem_erase.mpr
        ⟨eq',Finset.mem_inter.mpr ⟨hj,hin⟩⟩
      exact .inr (by simp [s,yOld _ hw,xC j (Finset.mem_erase.mp hin).2])
    · exact .inl (outOld j hj hin)
  have xu : x u = 0 := by
    rcases boundary H up with q|⟨w,hw,q⟩
    · have ys : y o = y u := along hy (by
        intro i hi
        simp only [Finset.mem_sdiff,Finset.mem_union] at *
        tauto) q
      unfold s at su
      omega
    · have ys : y w = y u := along hy (by
        intro i hi
        simp only [Finset.mem_sdiff,Finset.mem_union] at *
        tauto) q
      have hw' := all w (z.fresh.2.1 (mono (hH.trans Finset.sdiff_subset) hw))
      have xw := xH w hw
      unfold s at su hw'
      omega
  have zeroSum (v) (hv : v ∈ T) : x v + y v = 0 :=
    (all v hv).elim id (fun h => h.trans xu)
  have xY : Flat G Y x := by
    intro i hi
    by_cases h : i ∈ C ∪ H
    · exact hx i (Finset.mem_union_left _ h)
    have e := hy i (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩))
    have z₁ := zeroSum _ (z.fresh.2.1 (endpoints hi).1)
    have z₂ := zeroSum _ (z.fresh.2.1 (endpoints hi).2)
    omega
  intro v hv
  have eq := along xY Finset.Subset.rfl (z.fresh.2.2 o z.root v hv)
  have hv' := zeroSum v hv
  omega


end Switch

open Switch
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {T : Finset V} {o : V}
    {R X Y : Finset E} {p : ℕ} {P : Finset (Finset E)}

theorem first_group (z : Instance G T o R X Y p P) (hp : P.Nonempty) :
    ∃ A D, First G T R X Y p P A D := by
  obtain ⟨C,hC,u,hu,ho,hfree,hred⟩ := pendant z hp
  have hs := contained z.pieces hC
  have ht := z.fresh.2.1 (mono hs hu)
  obtain ⟨a,ha,link,hao⟩ := old_label z ht
  let Z := tips G o (X ∩ R)
  let U := (nodes G C).erase u
  let W := (Z ∩ U).erase a
  have hw : W ⊆ tips G o (X ∩ R) :=
    (Finset.erase_subset _ _).trans Finset.inter_subset_left
  have hmax : W.card ≤ p := by
    have h := size (z.fresh.1.mono G hs) (z.pieces.connected C hC) hu
    have eq : U.card = C.card := by
      unfold U
      rw [Finset.card_erase_of_mem hu,h]; omega
    exact (Finset.card_le_card ((Finset.erase_subset _ _).trans Finset.inter_subset_right :
      W ⊆ U)).trans (eq.le.trans (z.pieces.size C hC))
  have hmin : red R C ≤ W.card := by
    by_cases he : red R C = 1
    · have eu := ho (is_top z hC he)
      have ea := hao eu
      refine hred.trans (Finset.card_le_card ?_)
      intro v hv
      obtain ⟨hv,hi⟩ := Finset.mem_inter.mp hv
      have ne := (Finset.mem_erase.mp hi).1
      have no : v ≠ o := fun h => ne (h.trans eu.symm)
      exact Finset.mem_erase.mpr ⟨by rw [ea]; exact no,Finset.mem_inter.mpr
        ⟨Finset.mem_erase.mpr ⟨no,hv⟩,hi⟩⟩
    · have := z.pieces.color C hC
      omega
  obtain ⟨J,hJ,hc,he,clear,tops⟩ := supply z hC hw hmin
  have inc : edgeUnion J ⊆ Y \ C := by
    intro i hi
    obtain ⟨B,hb,hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨hne,hP⟩ := Finset.mem_erase.mp (hJ hb)
    exact Finset.mem_sdiff.mpr ⟨contained z.pieces hP hi,
      Finset.disjoint_left.mp (z.pieces.disjoint hP hC hne) hi⟩
  obtain ⟨D,hd,hdc,left,right⟩ := star_split z.old.1 z.oldRed hw
  have sub := Finset.insert_subset_iff.mpr ⟨hC,hJ.trans (Finset.erase_subset _ _)⟩
  have few := (Finset.card_insert_le C J).trans
    (Nat.add_le_add_right (hc.trans hmax) 1)
  refine ⟨insert C J,split_first z (Finset.insert_nonempty _ _) sub few hd
    (hdc.trans he.symm) ?_⟩
  rw [show edgeUnion (insert C J) = C ∪ edgeUnion J from Finset.biUnion_insert]
  exact rigid z hC u a hu ho hfree ha link hd W rfl left right inc clear tops

/-- F2. All forward exchanges are measured against the original X. -/
theorem F2 (z : Instance G T o R X Y p P) :
    ∃ S, Grouping G T R X p P S :=
  grouping_of_first (fun _ _ _ _ _ _ _ z' hp => first_group z' hp) z


end KSum.Balanced
