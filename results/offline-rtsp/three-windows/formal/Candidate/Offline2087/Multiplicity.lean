import Candidate.Offline2087.Sheets
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

section Compress
variable {A : Type} [DecidableEq A]
def trim : List A → List A
  | [] => []
  | x::l => let r := trim l
            if x ∈ r.erase x then r.erase x else x::r

theorem trim_sub (l : List A) : (trim l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons a l ih =>
    change (if a ∈ (trim l).erase a then (trim l).erase a else a::trim l).Sublist _
    split
    · exact .cons _ (List.erase_sublist.trans ih)
    · exact .cons_cons _ ih

theorem trim_mem {l : List A} {x : A} : x ∈ trim l ↔ x ∈ l := by
  refine ⟨fun u => (trim_sub l).subset u,?_⟩
  induction l with
  | nil => exact id
  | cons y l ih =>
    change _ → x ∈ (if y ∈ (trim l).erase y then (trim l).erase y else y::trim l)
    intro m
    rcases List.mem_cons.mp m with rfl|h
    · split
      · assumption
      · exact .head _
    split
    · next p =>
      by_cases t : x=y
      · rw [t];exact p
      · exact (List.mem_erase_of_ne t).mpr (ih h)
    · exact .tail _ (ih h)

theorem trim_count (l : List A) (x : A) : List.count x (trim l)≤2 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    by_cases eq : x=y
    · subst y
      change List.count x (if x∈(trim l).erase x then (trim l).erase x else x::trim l)≤_
      split
      · rw [List.count_erase_self];omega
      · next k =>
        have a := List.count_eq_zero.mpr k
        rw [List.count_erase_self] at a
        rw [List.count_cons_self];omega
    · change List.count x (if y∈(trim l).erase y then (trim l).erase y else y::trim l)≤_
      split
      · rw [List.count_erase_of_ne eq];exact ih
      · rw [List.count_cons_of_ne (Ne.symm eq)];exact ih

theorem trimmed_length (l : List A) (U : List A) (all : ∀ x, x∈U) :
    (trim l).length≤U.length*2 := by
  have f (r : List A) : r.length ≤ (U.map (fun a => List.count a r)).sum := by
    induction r with
    | nil => exact Nat.zero_le _
    | cons x r ih =>
      have m := all x
      obtain ⟨a,b,e⟩ := List.append_of_mem m
      have add (t : List A) :
          (t.map (fun y => List.count y r)).sum ≤
          (t.map (fun y => List.count y (x::r))).sum := by
        induction t with
        | nil => exact Nat.le_refl _
        | cons y t q =>
          simp only [List.map_cons,List.sum_cons]
          exact Nat.add_le_add List.count_le_count_cons q
      rw [e] at ih ⊢
      simp only [List.length_cons,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
        List.count_cons_self] at ih ⊢
      have := add a;have := add b;omega
  have p (t : List A) : (t.map (fun a => List.count a (trim l))).sum ≤ t.length*2 := by
    induction t with
    | nil => exact Nat.zero_le _
    | cons a t ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      have := trim_count l a;omega
  exact Nat.le_trans (f _) (p _)
end Compress

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V} {r : C × V}
    {K Q : Nat} {A B : Rat}

theorem trim_parity (g : Routes C V) (i : C) (x : V) :
    Network.odd x (paint (trim g) i)=Network.odd x (paint g i) := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    have edge (t : Routes C V) :
        Network.odd x (paint (e::t) i) =
          (Network.odd x (paint [e] i) ^^ Network.odd x (paint t i)) := by
      change Network.odd x (paint ([e]++t) i)=_
      rw [paint_join,odd_join]
    change Network.odd x (paint (if e∈(trim g).erase e then (trim g).erase e else e::trim g) i)=_
    rw [edge g,←ih]
    split
    · next h =>
      have p := List.perm_cons_erase (List.erase_subset h)
      have k := odd_perm (paint_perm p i) x
      rw [edge] at k
      rw [k];simp
    · exact edge _

theorem subsequence {A : Type} {l r : List A} (p : l.Sublist r) {w : A → Rat}
    (n : ∀ x, 0≤w x) : sumOn l w≤sumOn r w := by
  induction p with
  | slnil => exact Rat.le_refl
  | @cons l r e u ih =>
    change _ ≤ w e+sumOn r _
    have := n e;grind
  | cons_cons e _ ih => exact Rat.add_le_add_left.mpr ih

theorem trim_fees (f : Field C V) (g : Routes C V) (i : C) :
    suffix f (trim g) i≤suffix f g i := by
  apply subsequence (trim_sub g)
  intro e;split
  · exact f.d.pos ..
  · exact Rat.le_refl

theorem Legal.small (v : Legal f S p g) : Fits f S p g (trim g) := by
  have eq (i : C) (e) : e∈paint (trim g) i ↔ e∈paint g i := by rw [painted,trim_mem,painted]
  have a : Legal f S p (trim g) := by
    refine ⟨v.posts,fun _ m => v.roads _ (trim_mem.mp m),?_,?_,?_⟩
    · intro x t;obtain ⟨i,k,m⟩ := v.served x t
      refine ⟨i,k,?_⟩
      rcases List.mem_append.mp m with j|j
      · exact List.mem_append_left _ j
      · exact List.mem_append_right _ (vertices_monotone (fun _ n => (eq i _).mpr n) j)
    · intro i t a b e m
      exact v.connected i t a (fun _ u => b _ ((eq _ _).mpr u)) e ((eq _ _).mp m)
    · intro i x m;rw [trim_parity] at m;exact v.odd _ _ m
  exact ⟨a,trim_parity _,fun i _ _ _ _ k t m => k _ (fun e x => m e ((eq i e).mpr x))⟩
end Offline2087.Blocks
