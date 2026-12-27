import Candidate.Offline2087.Routes
import Candidate.Optimum

/-! Enumeration avoids guessing a comparison tree or computing a random
phase. Even outputs from an unsuccessful guess are read as orders of
physical visits followed by a direct trip home. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network
variable {V A : Type}

def choices (l : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => []::l.flatMap fun i => (choices l k).map (i :: ·)

theorem choices_iff {u l : List A} {k : Nat} : u ∈ choices l k ↔ u ⊆ l ∧ u.length ≤ k := by
  induction k generalizing u with
  | zero =>
    cases u <;> simp [choices]
  | succ k ih =>
    cases u with
    | nil => simp [choices]
    | cons a u =>
      simp only [choices,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map,
        List.cons.injEq,List.length_cons]
      constructor
      · rintro ⟨b,m,s,v,rfl,rfl⟩
        obtain ⟨h,z⟩ := ih.mp v
        exact ⟨List.cons_subset.mpr ⟨m,h⟩,by omega⟩
      · rintro ⟨m,n⟩;obtain ⟨x,y⟩ := List.cons_subset.mp m
        exact ⟨_,x,u,ih.mpr ⟨y,by omega⟩,rfl,rfl⟩

def intervals (l : List A) :=
  (List.range (l.length+1)).flatMap fun i =>
    (List.range (l.length+1)).map fun j => (l.drop i).take j

theorem interval_present (p a b : List A) : a ∈ intervals (p++a++b) := by
  unfold intervals
  refine List.mem_flatMap.mpr ⟨p.length,List.mem_range.mpr (by simp;omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨a.length,List.mem_range.mpr (by simp;omega),?_⟩
  rw [List.append_assoc,List.drop_left,List.take_left]

def fragments (vs : List V) (l : Graph V) :=
  l::(intervals (l++l)).flatMap fun a => vs.flatMap fun v =>
    (choices (complete vs) 4).map fun q => a++[(v,v)]++q

theorem fragments_complete {vs : List V} (full : ∀ v, v ∈ vs) {l a q : Graph V} {x : Edge V}
    (e : selected l a x) (n : q.length ≤ 4) : a++[stop x]++q ∈ fragments vs l := by
  have t : q ⊆ complete vs := fun _ _ => in_complete.mpr ⟨full _,full _⟩
  have m : a ∈ intervals (l++l) := by
    obtain ⟨p,r,h⟩ := selected_embed e
    rw [h];exact interval_present _ _ _
  exact .tail _ (List.mem_flatMap.mpr ⟨a,m,List.mem_flatMap.mpr
    ⟨_,full x.1,List.mem_map.mpr ⟨_,choices_iff.mpr ⟨t,n⟩,rfl⟩⟩⟩)

variable [DecidableEq V]

def menu (vs : List V) (o : V) (g l : Graph V) :=
  (fragments vs l).map (fun u => pathOf o (g++u))
def best (vs : List V) (d : Space V) (p : V → Rat) (o : V) (Q : Rat) (w : List (List V)) :=
  cheapest (via d o o) vs (w.filter (fun l => decide (Q ≤ gain vs p (o::l))))

def Succeeds (vs : List V) (d : Space V) (p : V → Rat) (o : V) (Q B : Rat) (w : List V) :=
  Q ≤ gain vs p (o::w) ∧ via d o o w ≤ B

theorem best_valid {vs : List V} {d : Space V} {p : V → Rat} {o : V} {Q B : Rat}
    (lo : Q ≤ sumOn vs p) {w : List (List V)} {l : List V} (m : l ∈ w)
    (ok : Succeeds vs d p o Q B l) : Succeeds vs d p o Q B (best vs d p o Q w) := by
  let F := w.filter (fun t => decide (Q ≤ gain vs p (o::t)))
  have h : best vs d p o Q w ∈ vs::F := cheapest_mem ..
  have k : l ∈ vs::F := .tail _ (List.mem_filter.mpr ⟨m,decide_eq_true ok.1⟩)
  refine ⟨?_,Rat.le_trans (cheapest_le (via d o o) vs F k) ok.2⟩
  rcases List.mem_cons.mp h with t|t
  · rw [t]
    have eq : gain vs p (o::vs)=sumOn vs p :=
      sumOn_congr vs (fun a v => ite_eq_left (.tail o v))
    rw [eq];exact lo
  · exact of_decide_eq_true (List.mem_filter.mp t).2

theorem limits {vs : List V} {p : V → Rat} (n : ∀ v ∈ vs, 0 ≤ p v)
    (seen : List V) : gain vs p seen ≤ sumOn vs p := by
  apply sumOn_mono;intro v h;have := n _ h;split <;> grind

end Offline2087.Quota
