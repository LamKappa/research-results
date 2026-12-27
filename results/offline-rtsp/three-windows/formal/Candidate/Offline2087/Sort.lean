import Candidate.Offline2087.BuildProgram

namespace Offline2087
open OnlineRTSP OnlineRTSP.Network

variable {A : Type}
def place (h : A → Rat) (l : List A) (x : A) :=
  l.filter (fun y => decide (h y<h x)) ++ x :: l.filter (fun y => !(decide (h y<h x)))
def sorted (h : A → Rat) (l : List A) := l.foldl (place h) []
def byRank (h : A → Rat) (l : List A) := l.Pairwise (fun u v => h u ≤ h v)

theorem byRank_step (h : A → Rat) (l : List A) (x : A) (s : byRank h l) :
    byRank h (place h l x) ∧ (place h l x).Perm (x::l) := by
  let p := fun y => decide (h y<h x)
  let g := fun y => !(p y)
  have first (y) (k : y ∈ l.filter p) : h y ≤ h x :=
    Rat.le_of_lt (of_decide_eq_true (List.mem_filter.mp k).2)
  have second (y) (k : y ∈ l.filter g) : h x ≤ h y := by
    have z := (List.mem_filter.mp k).2;unfold g p at z;grind
  constructor
  · rw [byRank,place,List.pairwise_append]
    refine ⟨List.Pairwise.filter _ s, List.pairwise_cons.mpr ⟨second,List.Pairwise.filter _ s⟩,?_⟩
    intro a m b n
    rcases List.mem_cons.mp n with rfl|t
    · exact first _ m
    · exact Rat.le_trans (first _ m) (second _ t)
  · have q : (l.filter p++l.filter g).Perm l := List.filter_append_perm ..
    exact (List.perm_middle).trans (List.Perm.cons _ q)

theorem sorted_all (h : A → Rat) (l : List A) :
    byRank h (sorted h l) ∧ (sorted h l).Perm l := by
  rw [← List.reverse_reverse l]
  generalize l.reverse=x
  induction x with
  | nil => exact ⟨List.Pairwise.nil,List.Perm.refl _⟩
  | cons a x ih =>
    rw [List.reverse_cons]
    obtain ⟨u,e⟩ := byRank_step h _ a ih.1
    have q : sorted h (x.reverse++[a])=place h (sorted h x.reverse) a := by
      rw [sorted,List.foldl_append];rfl
    rw [q]
    exact ⟨u,e.trans ((List.Perm.cons _ ih.2).trans (List.perm_append_singleton _ _).symm)⟩

open OnlineRTSP.Bit OnlineRTSP.Stack
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type} [∀ i, Codec (V i)]
    {l : ∀ i, List (V i)} {h : ∀ i, V i → Rat}

theorem sort_code (data : Calc n s l) (key : Apply n s h) :
    Calc n s (fun i => sorted (h i) (l i)) := by
  let F := fun i => sorted (h i)
  have nil : Calc n s (fun i => F i []) := PT.const data.input .tip
  have k := ((data.bound.plus (Bounded.const n 1)).times data.asDisplay.num.bound).plus
    (Bounded.const n 1)
  apply data.scan F nil
  · apply (k.reindex Visit.i).le
    intro j
    have eq : (F j.i j.prev).Perm j.prev := (sorted_all _ _).2
    have sub : F j.i j.prev ⊆ l j.i := fun _ m => by
      rw [j.eq];exact List.mem_append_left _ (eq.mem_iff.mp m)
    exact Nat.le_trans (width_list (fun _ m => width_mem (sub m)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_eq eq.length_eq) j.steps))
        (Nat.le_refl _))
  · intro y v prev ctx
    have k₀ := key.pull Visit.i ctx
    have p := (k₀.atArg v).use
    let less := fun (j : Visit l) x => decide (h j.i x < h j.i j.a)
    have a : Apply (fun j : Visit l => n j.i) y less := fun ⦃_ _⦄ k _ m u =>
      (((k₀.pull k m).atArg u).use.ratLt (p.pull k m)).calc
    have left := prev.masked a
    have right := prev.filter (fun j x => !(less j x))
      (fun x m => ((a.pull Visit.i m).atArg x).use.not)
    exact (left.append (v.cons right)).same (fun j => by
      simp only [F,sorted,List.foldl_append,List.foldl_cons,List.foldl_nil];rfl)

end Offline2087
