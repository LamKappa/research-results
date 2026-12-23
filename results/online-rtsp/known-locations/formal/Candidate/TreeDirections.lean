import Candidate.MarkerShare
import Candidate.SaleProgram
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}


theorem frontier (c : Covers live anchors g) (no : ¬live ⊆ anchors) :
    ∃ e ∈ g, (e.1 ∈ anchors ∧ e.2 ∉ anchors) ∨ (e.2 ∈ anchors ∧ e.1 ∉ anchors) := by
  apply Classical.byContradiction;intro miss
  have same : ConstantOn (fun x => decide (x ∈ anchors)) g := by
    intro i m
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun q => Classical.byContradiction (fun u => miss ⟨_,m,.inl ⟨q,u⟩⟩),
      fun q => Classical.byContradiction (fun u => miss ⟨_,m,.inr ⟨q,u⟩⟩)⟩
  exact no (fun _ m => of_decide_eq_true
    (c _ (fun _ z => decide_eq_true z) same _ m))

omit [DecidableEq V] in
theorem extend_direction (a : x ∈ anchors) (h : Branch.Delivers g (y::anchors) live) :
    Branch.Delivers ((x,y)::g) anchors live := by
  intro v m f r p
  apply h v m f
  · intro i q;rcases List.mem_cons.mp q with rfl|z
    · exact p _ (.head _) (r _ a)
    · exact r i z
  · exact fun _ q => p _ (.tail _ q)

omit [DecidableEq V] in
theorem consume (c : Covers live anchors (e::g)) (x : V)
    (h : ∀ f : V → Bool, (∀ z ∈ x::anchors, f z=true) → f e.1=f e.2) :
    Covers live (x::anchors) g := by
  intro f s r
  refine c f (fun _ m => s _ (.tail _ m)) ?_
  intro j m
  rcases List.mem_cons.mp m with rfl|m
  · exact h _ s
  · exact r _ m

structure Outwards (live anchors : List V) (g : Graph V) : Prop where
  localEdges : Local live g
  reached : Branch.Delivers g anchors live
  toward : ∀ e ∈ g, e.2 ∉ anchors

omit [DecidableEq V] in
theorem enlarge (a : x ∈ anchors) (v : y ∉ anchors) (i : x ∈ live) (j : y ∈ live)
    (p : Outwards live (y::anchors) h) : Outwards live anchors ((x,y)::h) := by
  refine ⟨?_,extend_direction a p.reached,?_⟩
  · intro e m;rcases List.mem_cons.mp m with rfl|z
    · exact ⟨i,j⟩
    · exact p.localEdges _ z
  · intro e m;rcases List.mem_cons.mp m with rfl|z
    · exact v
    · exact fun t => p.toward _ z (.tail _ t)

theorem orient (d : Space V) (loc : Local live g) (c : Covers live anchors g) :
    ∃ h, Outwards live anchors h ∧ sumOn h (fare d) ≤ sumOn g (fare d) := by
  suffices aux : ∀ n g anchors, (g : Graph V).length ≤ n → Local live g → Covers live anchors g →
      ∃ h, Outwards live anchors h ∧ sumOn h (fare d) ≤ sumOn g (fare d) from
    aux g.length g anchors (Nat.le_refl _) loc c
  clear loc c
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro g r size local0 covers
    by_cases all : live ⊆ r
    · exact ⟨[],⟨by simp [Local],fun _ m => Branch.own _ (all m),by simp⟩,
        nn_sum (fun _ _ => d.pos ..)⟩
    obtain ⟨e,m,k⟩ := frontier covers all
    obtain ⟨l,v,eq⟩ := List.mem_iff_append.mp m
    have perm : g.Perm (e::(l++v)) := eq ▸ List.perm_middle
    have z := (perm.length_eq)
    rw [List.length_cons] at z
    have inside := local0 _ m
    have sub : Local live (l++v) := fun _ u => local0 _ (perm.symm.subset (.tail _ u))
    have cn : Covers live r (e::(l++v)) :=
      fun f a p => covers f a (fun _ u => p _ (perm.subset u))
    rw [sum_perm perm]
    change ∃ h, _ ∧ sumOn h (fare d) ≤ fare d e+sumOn (l++v) (fare d)
    have go := ih (l++v).length (by omega) (l++v)
    rcases k with ⟨a,b⟩|⟨a,b⟩
    · have next := consume cn e.2 (fun f x => (x _ (.tail _ a)).trans (x _ (.head _)).symm)
      obtain ⟨h,p,lim⟩ := go _ (Nat.le_refl _) sub next
      exact ⟨_,enlarge a b inside.1 inside.2 p,Rat.add_le_add_left.mpr lim⟩
    · have next := consume cn e.1 (fun f x => (x _ (.head _)).trans (x _ (.tail _ a)).symm)
      obtain ⟨h,p,lim⟩ := go _ (Nat.le_refl _) sub next
      refine ⟨_,enlarge a b inside.2 inside.1 p,?_⟩
      change d.d e.2 e.1+sumOn h (fare d) ≤ d.d e.1 e.2+_
      rw [d.symm e.2 e.1]
      exact Rat.add_le_add_left.mpr lim

theorem witness_tree (d : Space V) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (liveND : live.Nodup) (home : o ∈ live) :
    ∃ h, Outwards live [o] h ∧ sumOn h (fare d) ≤ Price.mu pool live d := by
  have ⟨a,b,_⟩ := spanning_valid liveND home (fare d)
  obtain ⟨h,u,w⟩ := orient d a b
  have p := (Price.prices_for_tour all nd liveND home d).2.2.2
  rw [Stored.tree_eq pool all] at p
  exact ⟨h,u,Rat.le_trans w p⟩

end OnlineRTSP.Refill
