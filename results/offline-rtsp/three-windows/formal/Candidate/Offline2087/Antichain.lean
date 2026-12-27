import Candidate.Offline2087.District
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {V : Type} {U W T : Side V} {l : List (Side V)}

theorem cover_sub (a : WithinSet U W) (b : WithinSet W T) : WithinSet U T :=
  fun x u => b x (a x u)

def Upper (l t : List (Side V)) :=
  t⊆l ∧ t.Pairwise separate ∧ ∀ s∈l, ∃ q∈t, WithinSet s q

theorem antichain (nested : ∀ x∈l, ∀ y∈l, Nested x y) :
    ∃ t : List (Side V), Upper l t := by
  classical
  induction l with
  | nil => exact ⟨[],fun _ m => m,List.Pairwise.nil,fun _ m => False.elim (by contradiction)⟩
  | cons a l ih =>
    obtain ⟨m,u,v,h⟩ := ih (fun _ x _ y => nested _ (.tail _ x) _ (.tail _ y))
    by_cases test : ∃ z∈m, WithinSet a z
    · exact ⟨m,fun _ t => .tail _ (u t),v,
        fun _ t => (List.mem_cons.mp t).elim (fun e => e.symm ▸ test) (h _)⟩
    let keep := fun z => decide (¬WithinSet z a)
    refine ⟨a::m.filter keep,List.cons_subset.mpr ⟨.head _,fun _ r =>
      .tail _ (u (List.mem_filter.mp r).1)⟩,List.pairwise_cons.mpr ⟨?_,List.Pairwise.filter _ v⟩,?_⟩
    · intro d r x p
      obtain ⟨j,c⟩ := List.mem_filter.mp r
      have notInside : ¬WithinSet d a := of_decide_eq_true c
      by_cases t : d x=true
      · rcases nested a (.head _) d (.tail _ (u j)) ⟨x,p,t⟩ with b|b
        · exact False.elim (test ⟨_,j,b⟩)
        · contradiction
      · exact Bool.eq_false_iff.mpr t
    · intro z k
      rcases List.mem_cons.mp k with rfl|n
      · exact ⟨_,.head _,fun _ t => t⟩
      obtain ⟨q,j,c⟩ := h _ n
      by_cases r : WithinSet q a
      · exact ⟨_,.head _,cover_sub c r⟩
      · exact ⟨q,.tail _ (List.mem_filter.mpr ⟨j,decide_eq_true r⟩),c⟩

theorem cardinal [DecidableEq V] (p : l.Pairwise separate) {W : List V}
    (meets : ∀ S∈l, ∃ x∈W, S x=true) : l.length≤W.length := by
  induction l generalizing W with
  | nil => exact Nat.zero_le _
  | cons S l ih =>
    obtain ⟨q,z⟩ := List.pairwise_cons.mp p
    obtain ⟨x,k,t⟩ := meets S (.head _)
    have a := (List.perm_cons_erase k).length_eq
    have u : l.length ≤ (W.erase x).length := by
      apply ih z
      intro g m;obtain ⟨v,j,r⟩ := meets g (.tail _ m)
      have d : v≠x := by intro e;subst v;have := q g m x t;grind
      exact ⟨v,((List.mem_cons.mp ((List.perm_cons_erase k).mem_iff.mp j)).resolve_left d),r⟩
    rw [List.length_cons] at a ⊢;omega

def rest (T : Side V) (l : List (Side V)) (x : V) := T x && !(l.any (fun s => s x))
theorem rest_iff {x : V} : rest T l x=true ↔ T x=true ∧ ∀ y∈l, y x=false := by
  have q (b : Bool) : (!b)=true ↔ b=false := by cases b <;> decide
  simp only [rest,Bool.and_eq_true,q,List.any_eq_false];grind

theorem subdivision (u : l.Pairwise separate) (s : ∀ x∈l, WithinSet x T) :
    District T (rest T l::l) := by
  refine ⟨?_,List.pairwise_cons.mpr ⟨?_,u⟩⟩
  · intro x
    by_cases k : ∃ y∈l, y x=true
    · obtain ⟨y,m,p⟩ := k
      exact ⟨fun _ => ⟨y,.tail _ m,p⟩,fun _ => s _ m x p⟩
    · constructor
      · intro t;refine ⟨_,.head _,rest_iff.mpr ⟨t,?_⟩⟩
        intro y m;apply Bool.eq_false_iff.mpr;exact fun e => k ⟨y,m,e⟩
      · rintro ⟨y,m,q⟩
        rcases List.mem_cons.mp m with rfl|w
        · exact (rest_iff.mp q).1
        · exact s _ w _ q
  · intro y m x a;exact (rest_iff.mp a).2 _ m

end Offline2087.Blocks
