import Candidate.Offline2087.PriceWords

namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota

abbrev Word := List Bool × List (List Bool)
abbrev StateKey (C V : Type) := Post C V × Word × List Nat
def signatures (k : Nat) :=
  let bits := choices [false,true] k
  product bits (choices bits k)
section
variable {C V : Type} (f : Field C V)
def menu (N M K : Nat) : List (StateKey C V) :=
  product (choices (tags f) K) (product (signatures K) (choices (range f N) M))
variable [DecidableEq C] [DecidableEq V] (S : Side V)
def matchKey (q : StateKey C V) (g : Routes C V) :=
  examine f S q.1 g && decide (profile q.1 g=q.2.1) && decide (prices f g=q.2.2)
def keep (N M K : Nat) (R : List (Routes C V)) :=
  let rows := R.map trim
  (menu f N M K).flatMap fun key => (rows.find? (matchKey f S key)).toList
end

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V} {r : C × V}
    {K Q : Nat} {A B : Rat}

variable {N M : Nat} {R : List (Routes C V)} {z : StateKey C V}

theorem signature_present (w : p.length≤K) (g : Routes C V) :
    profile p g ∈ signatures K := by
  have k {A : Type} (f : A → Bool) (l : List A) (t : l.length≤K) :
      l.map f ∈ choices [false,true] K := by
    apply choices_iff.mpr
    refine ⟨?_,by rw [List.length_map];exact t⟩
    intro x _;cases x <;> simp
  apply pair_mem.mpr
  refine ⟨k _ _ w,choices_iff.mpr ⟨?_,by simp only [profile,List.length_map];exact w⟩⟩
  intro x m;obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact k _ _ w

theorem find_match {A : Type} (p : A → Bool) {l : List A} {a : A}
    (m : a∈l) (k : p a=true) : ∃ b, l.find? p=some b ∧ p b=true := by
  cases h : l.find? p with
  | none =>
    have := List.find?_eq_none.mp h a m;grind
  | some b => exact ⟨b,rfl,List.find?_some h⟩

theorem matches_iff (w : Regular f) :
    matchKey f S z g=true ↔ Legal f S z.1 g ∧ profile z.1 g=z.2.1 ∧ prices f g=z.2.2 := by
  simp only [matchKey,Bool.and_eq_true,decide_eq_true_eq,examine_iff w,and_assoc]

structure Retains (f : Field C V) (S : Side V) (K : Nat) (R D : List (Routes C V)) : Prop where
  covered : ∀ p : Post C V, p.length≤K → ∀ g∈R, Legal f S p g →
    ∃ h∈D, Fits f S p g h ∧ ∀ i, suffix f h i≤suffix f g i

theorem Grid.retain (w : Grid f N M) (S : Side V) (K : Nat) (R : List (Routes C V)) :
    Retains f S K R (keep f S N M K R) := by
  constructor
  intro p k g m v
  let z := (p,profile p (trim g),prices f (trim g))
  have present : z∈menu f N M K :=
    pair_mem.mpr ⟨choices_iff.mpr ⟨fun _ _ => w.toRegular.marker _,k⟩,
      pair_mem.mpr ⟨signature_present k _ ,w.present (w.toRegular.shorten g)⟩⟩
  have n := v.small
  have cond : matchKey f S z (trim g)=true :=
    (matches_iff w.toRegular).mpr ⟨n.valid,rfl,rfl⟩
  obtain ⟨b,h,x⟩ := find_match _ (List.mem_map.mpr ⟨g,m,rfl⟩ : trim g ∈ R.map trim) cond
  obtain ⟨u,q,y⟩ := (matches_iff w.toRegular).mp x
  refine ⟨b,List.mem_flatMap.mpr ⟨z,present,?_⟩,n.trans (n.valid.represent u q.symm),?_⟩
  · rw [h];exact .head _
  · intro i;rw [w.priced y i];exact trim_fees ..

theorem keep_size (f : Field C V) (S : Side V) (N M K : Nat) (R : List (Routes C V)) :
    (keep f S N M K R).length≤(menu f N M K).length := by
  unfold keep;dsimp only
  generalize menu f N M K=t
  induction t with
  | nil => exact Nat.zero_le _
  | cons x t ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    cases (R.map trim).find? (matchKey f S x) <;>
      simp only [Option.toList_none,Option.toList_some,List.length_nil,List.length_singleton] <;> omega

theorem keep_width (a : Regular f) (m : h ∈ keep f S N M K R) : h.length ≤ capacity f := by
  obtain ⟨z,_,q⟩ := List.mem_flatMap.mp m
  have p := List.mem_of_find?_eq_some (Option.mem_toList.mp q)
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp p;exact a.shorten _
end Offline2087.Blocks
