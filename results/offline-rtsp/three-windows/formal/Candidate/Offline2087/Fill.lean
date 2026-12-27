import Candidate.CutBound
import Candidate.Offline2087.Quanta

/-! Refine at most one boundary row per order. The original data in each
row may be a full forest and set of time labels. Row mass is not sampled
or rounded. -/
namespace Offline2087.Distribution
open OnlineRTSP OnlineRTSP.Network
abbrev Table (A : Type) := List (A × Rat)
variable {A B : Type}

def total (l : Table A) := sumOn l Prod.snd
def score (l : Table A) (f : A → Rat) := sumOn l (fun v => v.2*f v.1)
def mass (l : Table A) (p : A → Bool) := sumOn l (fun v => if p v.1 then v.2 else 0)
def positive (l : Table A) := ∀ a ∈ l, 0<a.2
def normalized (l : Table A) := positive l ∧ total l=1
def fine (d : Nat) (l : Table A) := ∀ a ∈ l, IntegralAt d a.2
def map (f : A → B) (l : Table A) : Table B := l.map fun v => (f v.1,v.2)

def fill (p : A → Bool) (f : A → A) : Rat → Table A → Table A
  | _,[] => []
  | t,(a,w)::l =>
      if t ≤ 0 then (a,w)::l
      else if p a then
        if w ≤ t then (f a,w)::fill p f (t-w) l
        else (f a,t)::(a,w-t)::l
      else (a,w)::fill p f t l

theorem map_total (f : A → B) (l : Table A) : total (map f l)=total l := by
  rw [map,total,sum_map];rfl
theorem map_mass (f : A → B) (p : B → Bool) (l : Table A) :
    mass (map f l) p=mass l (fun a => p (f a)) := by
  rw [map,mass,sum_map];rfl
theorem map_valid {l : Table A} (n : normalized l) (f : A → B) : normalized (map f l) := by
  refine ⟨?_,(map_total _ _).trans n.2⟩
  intro v m;obtain ⟨w,h,rfl⟩ := List.mem_map.mp m
  exact n.1 w h

theorem mass_nn {l : Table A} (n : positive l) (p : A → Bool) : 0 ≤ mass l p := by
  apply nn_sum;intro a m
  split
  · exact Rat.le_of_lt (n a m)
  · exact Rat.le_refl

theorem mass_fine {l : Table A} {d : Nat} (n : fine d l) (p : A → Bool) :
    IntegralAt d (mass l p) := by
  apply IntegralAt.sum;intro a m;split
  · exact n a m
  · exact IntegralAt.zero _

theorem score_const (l : Table A) (x : Rat) : score l (fun _ => x)=total l*x := sum_scale ..
theorem mass_score (l : Table A) (p : A → Bool) :
    mass l p=score l (fun a => if p a then 1 else 0) := by
  apply sumOn_congr;intro v _;split <;> grind
theorem score_neg (l : Table A) (f : A → Rat) :
    score l (fun a => -f a) = -score l f := by
  have q : score l (fun a => -f a)=(-1)*score l f := by
    unfold score;rw [←sum_left];apply sumOn_congr;intro v _;grind
  rw [q];grind

variable (p : A → Bool) (f : A → A) (t : Rat) (l : Table A)
theorem length_fill : (fill p f t l).length ≤ l.length+1 := by
  induction l generalizing t with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨x,w⟩ := x
    have := ih t;have := ih (t-w)
    rw [fill]
    split
    · omega
    · split
      · split
        · rw [List.length_cons,List.length_cons];omega
        · simp only [List.length_cons];omega
      · rw [List.length_cons,List.length_cons];omega

theorem total_fill : total (fill p f t l)=total l := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨x,w⟩ := x
    rw [fill];split
    · rfl
    · split
      · split
        · exact congrArg (w+·) (ih _)
        · change t+(w-t+total l)=w+total l;grind
      · exact congrArg (w+·) (ih _)

theorem positive_fill (n : positive l) : positive (fill p f t l) := by
  induction l generalizing t with
  | nil => exact n
  | cons a l ih =>
    obtain ⟨x,w⟩ := a
    have low : 0<w := n _ (.head _)
    have old : positive l := fun _ m => n _ (.tail _ m)
    rw [fill]
    split
    · exact n
    · split
      · split
        · intro v m;rcases List.mem_cons.mp m with rfl|m
          · exact low
          · exact ih _ old v m
        · intro v m;rcases List.mem_cons.mp m with rfl|m
          · change 0<t;grind
          · rcases List.mem_cons.mp m with rfl|m
            · change 0<w-t;grind
            · exact old v m
      · intro v m;rcases List.mem_cons.mp m with rfl|m
        · exact low
        · exact ih _ old v m

theorem fine_fill {d : Nat} (n : fine d l) (q : IntegralAt d t) :
    fine d (fill p f t l) := by
  induction l generalizing t with
  | nil => exact n
  | cons a l ih =>
    obtain ⟨x,w⟩ := a
    have z : IntegralAt d w := n _ (.head _)
    have old : fine d l := fun _ m => n _ (.tail _ m)
    rw [fill]
    split
    · exact n
    · split
      · split
        · intro v m;rcases List.mem_cons.mp m with rfl|m
          · exact z
          · exact ih _ old (q.sub z) v m
        · intro v m;rcases List.mem_cons.mp m with rfl|m
          · exact q
          · rcases List.mem_cons.mp m with rfl|m
            · exact z.sub q
            · exact old v m
      · intro v m;rcases List.mem_cons.mp m with rfl|m
        · exact z
        · exact ih _ old q v m

theorem rows (a) (m : a ∈ fill p f t l) :
    ∃ v ∈ l, a.1=v.1 ∨ p v.1=true ∧ a.1=f v.1 := by
  induction l generalizing t with
  | nil => contradiction
  | cons v l ih =>
    obtain ⟨x,w⟩ := v
    have old (a) (m : a ∈ (x,w)::l) : ∃ u ∈ (x,w)::l,
        a.1=u.1 ∨ p u.1=true ∧ a.1=f u.1 := ⟨_,m,.inl rfl⟩
    rw [fill] at m
    split at m
    · exact old _ m
    · next n =>
      split at m
      · next y =>
        split at m
        · rcases List.mem_cons.mp m with rfl|m
          · exact ⟨_,.head _,.inr ⟨y,rfl⟩⟩
          · obtain ⟨u,v,h⟩ := ih _ m;exact ⟨_,.tail _ v,h⟩
        · rcases List.mem_cons.mp m with rfl|m
          · exact ⟨_,.head _,.inr ⟨y,rfl⟩⟩
          · rcases List.mem_cons.mp m with rfl|m
            · exact ⟨_,.head _,.inl rfl⟩
            · exact ⟨_,.tail _ m,.inl rfl⟩
      · rcases List.mem_cons.mp m with rfl|m
        · exact ⟨_,.head _,.inl rfl⟩
        · obtain ⟨u,v,h⟩ := ih _ m;exact ⟨_,.tail _ v,h⟩
end Offline2087.Distribution
