import Candidate.Offline2087.Cyclic
import Candidate.Road

/-! Credit once per vertex, even for arbitrary cyclic rotations and
repeated visits. Marking the last occurrence is only for the proof. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network
variable {V : Type} [DecidableEq V]

def gain (vs : List V) (p : V → Rat) (seen : List V) :=
  sumOn vs (fun v => if v ∈ seen then p v else 0)
def sources (l : Graph V) := l.map Prod.fst
abbrev Mark (V : Type) := Edge V × Rat

def decorate (vs : List V) (p : V → Rat) : Graph V → List (Mark V)
  | [] => []
  | e::l =>
    (e,sumOn vs (fun v => if v=e.1 ∧ v ∉ sources l then p v else 0)) :: decorate vs p l

theorem recover (vs : List V) (p : V → Rat) (l : Graph V) :
    (decorate vs p l).map Prod.fst=l := by
  induction l <;> simp_all [decorate]

def mark (S : V → Prop) [DecidablePred S] (t : Mark V) := if S t.1.1 then t.2 else 0

theorem envelope (vs : List V) (p : V → Rat) (S : V → Prop) [DecidablePred S] (l : Graph V) :
    sumOn (decorate vs p l) (mark S) =
      sumOn vs (fun v => if S v ∧ v ∈ sources l then p v else 0) := by
  induction l with
  | nil => simp only [decorate,sources,List.map_nil,List.not_mem_nil,and_false,ite_false,all_zero];rfl
  | cons e l ih =>
    change (if S e.1 then sumOn vs (fun v => if v=e.1 ∧ v ∉ sources l then p v else 0) else 0)
      + sumOn (decorate vs p l) (mark S)=_
    rw [ih]
    by_cases s : S e.1
    · rw [ite_eq_left s,←sumOn_add]
      apply sumOn_congr
      intro v _
      simp only [sources,List.map_cons,List.mem_cons]
      grind
    · rw [ite_eq_right s,Rat.zero_add]
      apply sumOn_congr;intro v _
      simp only [sources,List.map_cons,List.mem_cons]
      grind

theorem sum_mark (vs : List V) (p : V → Rat) (l : Graph V) :
    sumOn (decorate vs p l) Prod.snd = gain vs p (sources l) := by
  have h := envelope vs p (fun _ => True) l
  have eq : @mark V (fun _ => True) _ = Prod.snd := by funext t;rw [mark,ite_eq_left trivial]
  rw [eq] at h
  simp only [true_and] at h;exact h

theorem gain_nn {vs : List V} {p : V → Rat} (n : ∀ v ∈ vs, 0 ≤ p v) (seen : List V) :
    0 ≤ gain vs p seen := by
  apply nn_sum;intro v m;split
  · exact n _ m
  · exact Rat.le_refl

theorem gain_le {vs : List V} {p : V → Rat} (n : ∀ v ∈ vs, 0 ≤ p v)
    {seen other : List V} (sub : ∀ v ∈ vs, v ∈ seen → v ∈ other) :
    gain vs p seen ≤ gain vs p other := by
  apply sumOn_mono;intro v m
  have a := n _ m
  have b := sub _ m
  grind

theorem mark_nn {vs : List V} {p : V → Rat} (n : ∀ v ∈ vs, 0 ≤ p v)
    (l : Graph V) : ∀ q ∈ decorate vs p l, 0 ≤ q.2 := by
  induction l with
  | nil => simp [decorate]
  | cons e l ih =>
    intro q h
    rcases List.mem_cons.mp h with eq|m
    · subst q;apply nn_sum;intro v m
      split
      · exact n _ m
      · exact Rat.le_refl
    · exact ih q m

theorem prefix_gain {vs : List V} {p : V → Rat} (n : ∀ v ∈ vs, 0 ≤ p v)
    {l : Graph V} {a : List (Mark V)} {x : Mark V}
    (sel : selected (decorate vs p l) a x) :
    sumOn (a++[x]) Prod.snd ≤ gain vs p (sources ((a++[x]).map Prod.fst)) := by
  let z := sources ((a++[x]).map Prod.fst)
  let S := fun v => v ∈ z
  obtain ⟨i,j,b,h,e⟩ := sel
  have eq : (decorate vs p l).Perm ((a++[x])++b) := by
    rw [h,List.append_assoc,List.singleton_append,←e]
    exact List.perm_append_comm
  have mem (q : Mark V) (m : q ∈ a++[x]) : S q.1.1 :=
    List.mem_map.mpr ⟨q.1,List.mem_map.mpr ⟨q,m,rfl⟩,rfl⟩
  have e₁ := sum_perm eq (mark S)
  rw [envelope,sum_append,sumOn_congr (a++[x])
    (f:=mark S) (g:=Prod.snd) (fun q m => ite_eq_left (mem q m))] at e₁
  have z₀ : 0 ≤ sumOn b (mark S) := by
    apply nn_sum;intro q m
    unfold mark;split
    · exact mark_nn n l q (eq.mem_iff.mpr (List.mem_append_right _ m))
    · exact Rat.le_refl
  have sub : sumOn vs (fun v => if S v ∧ v ∈ sources l then p v else 0) ≤ gain vs p z := by
    apply sumOn_mono;intro v m;have := n v m;unfold S;grind
  rw [e₁] at sub
  exact Rat.le_trans (by grind) sub

theorem block {vs : List V} {p : V → Rat} (n : ∀ v ∈ vs, 0 ≤ p v)
    (l : Graph V) (d : Space V) {θ : Rat} (lo : 0 < θ) (hi : θ ≤ 1)
    (lpos : 0 < sumOn l (fare d)) :
    ∃ a x, selected l a x ∧ sumOn a (fare d) < θ*sumOn l (fare d) ∧
      θ*gain vs p (sources l) ≤ gain vs p (sources (a++[x])) := by
  let w := fun t : Mark V => fare d t.1
  have c : sumOn (decorate vs p l) w=sumOn l (fare d) := by
    rw [←sum_map (decorate vs p l) Prod.fst (fare d),recover]
  obtain ⟨a,x,sel,short,cov⟩ := selected_short (decorate vs p l) w Prod.snd θ
    (by rwa [c]) (by rw [sum_mark];exact gain_nn n _) lo hi
  rw [sum_mark] at cov
  rw [c] at short
  refine ⟨a.map Prod.fst,x.1,?_,?_,?_⟩
  · obtain ⟨i,j,b,h,e⟩ := sel
    refine ⟨i.map Prod.fst,j.map Prod.fst,b.map Prod.fst,?_,?_⟩
    · rw [←List.map_append,←h,recover]
    · rw [←List.map_append,e,List.map_append,List.map_cons]
  · rw [sum_map];exact short
  · have a₁ := Rat.le_trans cov (prefix_gain n sel)
    rwa [List.map_append,List.map_singleton] at a₁

end Offline2087.Quota
