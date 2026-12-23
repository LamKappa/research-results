import Result
namespace UnknownLocations.Paper
open OnlineRTSP.Network (Covers Local ConstantOn spanning spanning_valid tree_minimal)
variable {A B l : List Job} {r s : Rat} {f : Solver}

def H (B : List Job) := ((perms B).map (walk depot)).min?.getD 0
def mst (B : List Job) := spanning (depot :: B) depot weight
def W (B : List Job) := bill (mst B)
def L (f : Solver) (B : List Job) := walk depot (guarded (liftSites f) B)

theorem H_ok (B : List Job) :
    (∃ l : List Job, l.Perm B ∧ walk depot l = H B) ∧
    ∀ l : List Job, l.Perm B → H B ≤ walk depot l := by
  have v : walk depot B ∈ (perms B).map (walk depot) :=
    List.mem_map.mpr ⟨B,all_orders.mpr (.refl _),rfl⟩
  unfold H
  cases h : ((perms B).map (walk depot)).min? with
  | none =>
    rw [List.min?_eq_none_iff.mp h] at v
    contradiction
  | some b =>
    obtain ⟨a,low⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨l,mem,e⟩ := List.mem_map.mp a
    exact ⟨⟨l,all_orders.mp mem,e⟩,fun y p => low _ (List.mem_map.mpr ⟨y,all_orders.mpr p,rfl⟩)⟩

theorem weight_eq (g : List Edge) : bill g = OnlineRTSP.sumOn g weight := by
  induction g with
  | nil => rfl
  | cons e g ih => rw [bill,ih];rfl

theorem nodup (m : Calendar A) (sub : B ⊆ A) (nd : B.Nodup) : (depot :: B).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,nd⟩
  intro h
  have := (m.rows.item (sub h)).1
  simp [depot] at this

theorem minimum (m : Calendar A) (sub : B ⊆ A) (nd : B.Nodup) :
    Local (depot :: B) (mst B) ∧ OnlineRTSP.Network.Covers (depot :: B) [depot] (mst B) ∧
    (mst B).length+1 = (depot :: B).length ∧
    ∀ g, Local (depot :: B) g → OnlineRTSP.Network.Covers (depot :: B) [depot] g →
      W B ≤ bill g := by
  have n := nodup m sub nd
  obtain ⟨a,b,c⟩ := spanning_valid n (List.mem_cons_self ..) weight
  refine ⟨a,b,c,?_⟩
  intro g loc cov
  have sa : depot :: B ⊆ depot :: A := List.cons_subset.mpr
    ⟨List.mem_cons_self ..,List.subset_cons_of_subset _ sub⟩
  rw [W,weight_eq,weight_eq]
  exact tree_minimal (.head _) (by simp) n loc cov
    (fun e h => m.valid _ (sa h.1) _ (sa h.2))

theorem toCuts {g : List Edge} (loc : Local (depot :: B) g)
    (cov : OnlineRTSP.Network.Covers (depot :: B) [depot] g) (ne : depot ∉ B) :
    Connects (depot :: B) B g := by
  classical
  intro U inside live
  apply Classical.byContradiction
  intro no
  let col := fun a => decide (¬U a)
  have same : ConstantOn col g := by
    intro e h
    have src := loc e h
    have iff : U e.1 ↔ U e.2 := by
      constructor
      · intro v; apply Classical.byContradiction
        intro u; exact no ⟨_,_,v,u,src.2,.inl h⟩
      · intro v; apply Classical.byContradiction
        intro u; exact no ⟨_,_,v,u,src.1,.inr h⟩
    simp [col,iff]
  have root : ¬ U depot := fun h => ne (inside depot h)
  obtain ⟨x,hx⟩ := live
  have z := cov col (by simp [col,root]) same x (List.mem_cons.mpr (.inr (inside _ hx)))
  exact of_decide_eq_true z hx

theorem W_path (m : Calendar A) (sub : B ⊆ A) (nd : B.Nodup) (ne : B ≠ [])
    (p : l.Perm B) : W B ≤ tailCost l := by
  cases l with
  | nil => exact False.elim (ne p.symm.eq_nil)
  | cons x l =>
    obtain ⟨_,_,_,low⟩ := minimum m sub nd
    have loc : Local (depot :: B) (edges x l) := fun _ h => edge_src p.subset _ h
    have cov : OnlineRTSP.Network.Covers (depot :: B) [depot] (edges x l) := by
      intro c r same j hj
      have root := r depot (by simp)
      rcases List.mem_cons.mp hj with e|e
      · exact e.symm ▸ root
      have a : ∀ x l, ConstantOn c (edges x l) → ∀ j ∈ x::l, c j = true := by
        intro y t
        induction t generalizing y with
        | nil =>
          intro w i hi; have := w (y,depot) (by simp [edges])
          rw [List.mem_singleton.mp hi];exact this.trans root
        | cons k t ih =>
          intro w i hi
          have u := ih k (fun _ h => w _ (List.mem_cons.mpr (.inr h)))
          rcases List.mem_cons.mp hi with e|e
          · subst i;exact (w (y,k) (.head _)).trans (u k (.head _))
          · exact u _ e
      exact a _ _ same _ (p.mem_iff.mpr e)
    simpa only [bill_edges,tailCost] using low _ loc cov

theorem lemma_one (p : 1 ≤ r) (ok : Plain r f) (m : Calendar A) (sub : B ⊆ A) (nd : B.Nodup) :
    (L f B ≤ r*H B ∧ L f B ≤ 2*W B) ∧
    (B ≠ [] → ∀ t : Rat, (∀ x ∈ B, t ≤ x.time) → H B ≤ OPT A ∧ W B ≤ OPT A - t) := by
  obtain ⟨loc,cov,_⟩ := minimum m sub nd
  have co := toCuts loc cov (List.nodup_cons.mp (nodup m sub nd)).1
  have sa : depot :: B ⊆ depot :: A := List.cons_subset.mpr
    ⟨List.mem_cons_self ..,List.subset_cons_of_subset _ sub⟩
  have tree := (grow_bound m [] B (mst B) B.length (by omega) nd sub
    (fun e h => ⟨sa (loc e h).1,sa (loc e h).2⟩) co).2
  have cap : walk depot (fallback B) ≤ 2*W B := by
    change walk depot (fallback B) ≤ dist depot depot + 2*W B at tree
    rw [show dist depot depot = 0 by simp [dist], Rat.zero_add] at tree
    exact tree
  obtain ⟨l,ord,eq⟩ := (H_ok B).1
  have bound := (lift_circle m p ok).bound B sub nd l ord
  rw [eq] at bound
  constructor
  · simp only [L,guarded]
    split <;> grind
  · intro ne t late
    obtain ⟨y,perm,h⟩ := (optimum A).1
    have small := sub.trans perm.symm.subset
    have prior := (H_ok B).2 _ (retained_perm nd small)
    have short := (shortcut m (retained B y).1 perm.subset (List.mem_cons_self ..)).1
    have := h.budget
    obtain ⟨w,u,v,e⟩ := h.suffix ne small late
    have wt := W_path m sub nd ne (retained_perm nd u)
    have ss := (shortcut m (retained B w).1 (v.trans perm.subset) (List.mem_cons_self ..)).2
    grind

#print axioms lemma_one
end UnknownLocations.Paper
