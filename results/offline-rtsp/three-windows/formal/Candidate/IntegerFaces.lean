import Candidate.WeakLP
import Candidate.Perturb
namespace OnlineRTSP.Polytope
open Network

structure Plane (I : Type) where
  normal : I → Int
  limit : Int

variable {I : Type}
def normal (a : Plane I) : Vec I := fun i => (a.normal i:Rat)
def value (l : List I) (x : Vec I) (a : Plane I) := dot l (normal a) x
def valid (l : List I) (P : List (Plane I)) (x : Vec I) :=
  ∀ a ∈ P, value l x a ≤ (a.limit:Rat)
def horizontal (l : List I) (P : List (Plane I)) (x h : Vec I) :=
  ∀ a ∈ P, value l x a=(a.limit:Rat) → value l h a=0
def isolated (l : List I) (P : List (Plane I)) (x : Vec I) :=
  ∀ h, horizontal l P x h → ∀ i ∈ l, h i=0
def bounded (l : List I) (P : List (Plane I)) (B : Rat) :=
  ∀ x, valid l P x → ∀ i ∈ l, mag (x i) ≤ B
def freeCount (l : List I) (P : List (Plane I)) (x : Vec I) :=
  (P.filter fun a => decide (value l x a < (a.limit:Rat))).length
def ratio (l : List I) (x h : Vec I) (a : Plane I) :=
  ((a.limit:Rat)-value l x a)/value l h a

variable {l : List I} {P : List (Plane I)} {x h c : Vec I} {B : Rat}
theorem forward (l : List I) (a : Plane I) (x h : Vec I) (t : Rat) :
    value l (plus x (scale t h)) a=value l x a+t*value l h a := by
  unfold value;rw [dot_plus,dot_scale]

theorem positive_facet (cap : bounded l P B) (feas : valid l P x)
    (ne : ∃ i ∈ l, h i ≠ 0) :
    ∃ a ∈ P, 0 < value l h a := by
  classical
  apply Classical.byContradiction
  intro missing
  have still (t : Rat) (p : 0 ≤ t) : valid l P (plus x (scale t h)) := by
    intro a m
    have neg := Rat.not_lt.mp (show ¬0 < value l h a from fun q => missing ⟨_,m,q⟩)
    have z := Rat.mul_le_mul_of_nonneg_left neg p
    rw [forward];have := feas a m;grind
  obtain ⟨i,m,d⟩ := ne
  have old := cap _ feas i m
  have num : 0 < B+1 := by unfold mag at old;grind
  let t := (2*(B+1))/mag (h i)
  have f : 0 < mag (h i) := by unfold mag;grind
  have eq : t*mag (h i)=2*(B+1) := Rat.div_mul_cancel (Rat.ne_of_gt f)
  have nt : 0 ≤ t := by apply Rat.le_of_mul_le_mul_right _ f;grind
  have test := cap _ (still t nt) i m
  simp only [mag,plus,scale] at test old
  by_cases direction : 0 ≤ h i
  · rw [show mag (h i)=h i by unfold mag;grind] at eq
    grind
  · rw [show mag (h i)= -h i by unfold mag;grind] at eq
    grind

theorem move_to_boundary (cap : bounded l P B) (feas : valid l P x)
    (ne : ∃ i ∈ l, h i≠0) (preserve : horizontal l P x h) :
    ∃ t : Rat, 0 < t ∧ valid l P (plus x (scale t h)) ∧
      freeCount l P (plus x (scale t h)) < freeCount l P x := by
  obtain ⟨a,m,p⟩ := positive_facet cap feas ne
  let blocking := P.filter fun f => decide (0 < value l h f)
  have first : a ∈ blocking := List.mem_filter.mpr ⟨m,decide_eq_true p⟩
  have pick : ∃ b ∈ blocking, ∀ g ∈ blocking, ratio l x h b ≤ ratio l x h g := by
    cases e : blocking with
    | nil => rw [e] at first;contradiction
    | cons u us => exact ⟨_,cheapest_mem (ratio l x h) u us,fun _ v => cheapest_le _ u us v⟩
  obtain ⟨b,m,least⟩ := pick
  obtain ⟨mb,up⟩ := List.mem_filter.mp m
  have increase : 0 < value l h b := of_decide_eq_true up
  have slack : value l x b < (b.limit:Rat) := by
    have fit := feas b mb
    have tight := preserve b mb;grind
  let t := ratio l x h b
  have eq : t*value l h b=(b.limit:Rat)-value l x b :=
    Rat.div_mul_cancel (Rat.ne_of_gt increase)
  have positive : 0 < t := by rw [←Rat.mul_lt_mul_right increase,eq];grind
  refine ⟨t,positive,?_,?_⟩
  · intro f hf
    rw [forward]
    by_cases open' : 0 < value l h f
    · have k : t ≤ ratio l x h f := least f (List.mem_filter.mpr ⟨hf,decide_eq_true open'⟩)
      have v := Rat.mul_le_mul_of_nonneg_right k (Rat.le_of_lt open')
      rw [ratio,Rat.div_mul_cancel (Rat.ne_of_gt open')] at v
      grind
    · have z := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp open') (Rat.le_of_lt positive)
      have f0 := feas f hf;grind
  · unfold freeCount
    refine Join.strict_progress _ _ ?_ mb (decide_eq_true slack) (decide_eq_false ?_)
    · intro f hf q
      apply decide_eq_true
      have u := feas f hf
      replace q := of_decide_eq_true q
      rw [forward] at q
      by_cases p : value l x f=(f.limit:Rat)
      · rw [preserve f hf p] at q;grind
      · grind
    · rw [forward];grind

theorem either_direction (keep : horizontal l P x h) :
    horizontal l P x (scale (-1) h) := by
  intro a m e
  have q : dot l (normal a) h=0 := keep a m e
  rw [value,dot_scale,q];grind

theorem dominant_vertex (cap : bounded l P B) (feas : valid l P x) (c : Vec I) :
    ∃ y, valid l P y ∧ isolated l P y ∧ dot l c y ≤ dot l c x := by
  classical
  suffices ∀ k, ∀ z, freeCount l P z ≤ k → valid l P z →
      ∃ y, valid l P y ∧ isolated l P y ∧ dot l c y ≤ dot l c z from
    this _ x (Nat.le_refl _) feas
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro z room ok
    by_cases stop : isolated l P z
    · exact ⟨z,ok,stop,Rat.le_refl⟩
    have cert : ∃ d, horizontal l P z d ∧ (∃ i ∈ l, d i≠0) := by
      apply Classical.byContradiction;intro no
      exact stop (fun d h i m => Classical.byContradiction (fun bad => no ⟨d,h,i,m,bad⟩))
    obtain ⟨d,w,i,m,r⟩ := cert
    have descend : ∃ h, horizontal l P z h ∧ (∃ i ∈ l, h i≠0) ∧ dot l c h ≤ 0 := by
      by_cases neg : dot l c d ≤ 0
      · exact ⟨d,w,⟨i,m,r⟩,neg⟩
      · exact ⟨_,either_direction w,⟨i,m,by unfold scale;grind⟩,by rw [dot_scale];grind⟩
    obtain ⟨h,p,d0,u⟩ := descend
    obtain ⟨t,tp,new,e⟩ := move_to_boundary cap ok d0 p
    obtain ⟨y,a,b,v⟩ := ih _ (Nat.lt_of_lt_of_le e room) _ (Nat.le_refl _) new
    rw [dot_plus,dot_scale] at v
    have q := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt tp)
    exact ⟨y,a,b,by grind⟩

end OnlineRTSP.Polytope
