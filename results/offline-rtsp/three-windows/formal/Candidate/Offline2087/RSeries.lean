import Candidate.Offline2087.RCompact
import Candidate.Offline2087.FixedFamily

namespace Offline2087.Completion
open OnlineRTSP OnlineRTSP.Network
variable {A : Type}

def series : List A → (A → R) → R
  | [],_ => embed 0
  | a::l,v => v a+series l v

theorem tracks_sum {l : List A} {q : Nat → A → Rat} {v : A → R}
    (h : ∀ a∈l, Tracks (fun n => q n a) (v a)) :
    Tracks (fun n => sumOn l (q n)) (series l v) := by
  induction l with
  | nil => exact fixed 0
  | cons a l ih => exact (h a (.head _)).add (ih (fun b m => h b (.tail _ m)))

theorem real_add {a b c d : R} (p : a≤c) (q : b≤d) : a+b≤c+d := by
  obtain ⟨u,rfl⟩ := represent a
  obtain ⟨v,rfl⟩ := represent b
  obtain ⟨w,rfl⟩ := represent c
  obtain ⟨z,rfl⟩ := represent d
  have x := (follows u).maximum (follows w)
  have y := (follows v).maximum (follows z)
  rw [max_right p] at x
  rw [max_right q] at y
  exact ((follows u).add (follows v)).le (x.add y) (by intro n;grind)

theorem series_mono {l : List A} {a b : A → R} (p : ∀ i∈l, a i≤b i) :
    series l a ≤ series l b := by
  induction l with
  | nil => exact le_refl _
  | cons i l ih => exact real_add (p _ (.head _)) (ih (fun j t => p _ (.tail _ t)))

theorem series_embed (l : List A) (q : A → Rat) :
    series l (fun a => embed (q a)) = embed (sumOn l q) :=
  (tracks_sum (q:=fun _ => q) (l:=l) (fun i _ => fixed (q i))).same_limit (fixed _)

theorem subsequence {l : List A} {q : Nat → A → Rat}
    (h : ∀ n, ∀ i∈l, 0≤q n i ∧ q n i≤1) :
    ∃ (k : Nat → Nat) (v : A → R),
      (∀ n, n≤k n) ∧ ∀ i∈l, Tracks (fun n => q (k n) i) (v i) := by
  classical
  obtain ⟨k,m,s⟩ := compact l q h
  let v (i : A) := if p : i∈l then Classical.choose (s i p) else embed 0
  refine ⟨k,v,m,fun i t => ?_⟩
  rw [show v i=Classical.choose (s i t) from dite_eq_left t]
  exact Classical.choose_spec (s i t)

theorem track_majorants (x : A → R) : ∃ q : Nat → A → Rat,
    (∀ i, Tracks (fun n => q n i) (x i)) ∧ (∀ n i, x i≤embed (q n i)) := by
  have u (i) := rational_majorants (x i)
  exact ⟨fun n i => Classical.choose (u i) n, fun i => (Classical.choose_spec (u i)).1,
    fun n i => (Classical.choose_spec (u i)).2 n⟩

def bill (l : List A) (a : Join.Mask A) (v : A → R) :=
  series l (fun i => if a i then v i else embed 0)

theorem tracks_bill {l : List A} {q : Nat → A → Rat} {v : A → R}
    (h : ∀ a∈l, Tracks (fun n => q n a) (v a)) (a : Join.Mask A) :
    Tracks (fun n => Join.bill l a (q n)) (bill l a v) := by
  unfold Join.bill bill
  apply tracks_sum (q:=fun n => Join.chooseOn a (q n))
  intro i m
  unfold Join.chooseOn
  by_cases k : a i=true
  · simp only [ite_eq_left k];exact h i m
  · simp only [ite_eq_right k];exact fixed 0

theorem bill_embed (l : List A) (a : Join.Mask A) (q : A → Rat) :
    bill l a (fun i => embed (q i))=embed (Join.bill l a q) :=
  (tracks_bill (q:=fun _ => q) (l:=l) (fun i _ => fixed (q i)) a).same_limit (fixed _)

theorem bill_mono {l : List A} (a : Join.Mask A) {x y : A → R}
    (p : ∀ i∈l, x i≤y i) : bill l a x≤bill l a y := by
  apply series_mono;intro i m
  split
  · exact p i m
  · exact le_refl _
end Offline2087.Completion
