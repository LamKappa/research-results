import Candidate.CutBound
import Candidate.Optimum

/-! Finite rational rows. The support, coefficients, and a deterministic
representative are explicit. No product distribution is assumed. -/
namespace Offline2087
open OnlineRTSP OnlineRTSP.Network

structure Mix (A : Type) where
  rows : List A
  weight : A → Rat
  nn : ∀ a ∈ rows, 0 ≤ weight a
  total : sumOn rows weight=1

namespace Mix
variable {A B : Type} (s : Mix A)
def avg (f : A → Rat) := sumOn s.rows (fun a => s.weight a * f a)
def prob (p : A → Bool) := s.avg (fun a => if p a then 1 else 0)
def pick (p : A → Rat) (x : A) := cheapest p x s.rows

theorem inhabited : ∃ a, a ∈ s.rows := by
  have h := s.total
  cases e : s.rows with
  | nil => rw [e] at h;change (0:Rat)=1 at h;grind
  | cons a l => exact ⟨a,.head _⟩

theorem agree {f g : A → Rat} (h : ∀ a ∈ s.rows, f a = g a) :
    s.avg f = s.avg g := sumOn_congr s.rows (fun a m => by rw [h a m])

theorem mono {f g : A → Rat} (h : ∀ a ∈ s.rows, f a ≤ g a) :
    s.avg f ≤ s.avg g :=
  sumOn_mono s.rows (fun a m => Rat.mul_le_mul_of_nonneg_left (h a m) (s.nn a m))

theorem const (x : Rat) : s.avg (fun _ => x) = x := by
  rw [avg,sum_scale,s.total,Rat.one_mul]

theorem scale (f : A → Rat) (x : Rat) : s.avg (fun a => f a*x) = s.avg f*x := by
  unfold avg;rw [←sum_scale]
  apply sumOn_congr;intro a _;exact (Rat.mul_assoc ..).symm

theorem leftScale (x : Rat) (f : A → Rat) : s.avg (fun a => x*f a) = x*s.avg f := by
  rw [s.agree (g:=fun a => f a*x) (fun _ _ => Rat.mul_comm ..),s.scale,Rat.mul_comm]

theorem add (f g : A → Rat) : s.avg (fun a => f a+g a) = s.avg f+s.avg g := by
  unfold avg;rw [←sumOn_add];apply sumOn_congr;intro a _;exact Rat.mul_add ..

theorem sum (l : List B) (f : A → B → Rat) :
    s.avg (fun a => sumOn l (f a)) = sumOn l (fun b => s.avg (fun a => f a b)) := by
  unfold avg
  simp only [←sum_left]
  exact commute s.rows l (fun a b => s.weight a*f a b)

theorem rep (f : A → Rat) {x : A} (m : x ∈ s.rows) :
    s.pick f x ∈ s.rows ∧ f (s.pick f x) ≤ s.avg f := by
  have c : ∀ a ∈ s.rows, f (s.pick f x) ≤ f a := fun _ h => cheapest_le f x s.rows (.tail _ h)
  have l := s.mono c
  rw [s.const] at l
  refine ⟨?_,l⟩
  rcases List.mem_cons.mp (cheapest_mem f x s.rows) with e|t
  · unfold pick;rw [e];exact m
  · exact t

theorem exists_under (f : A → Rat) : ∃ x ∈ s.rows, f x ≤ s.avg f := by
  obtain ⟨a,p⟩ := s.inhabited
  exact ⟨_,s.rep f p⟩

theorem prob_mono {p q : A → Bool} (h : ∀ a ∈ s.rows, p a=true → q a=true) :
    s.prob p ≤ s.prob q := by
  apply s.mono;intro a e;have := h a e;grind

theorem prob_const (p : A → Bool) (h : ∀ a ∈ s.rows, p a=true) : s.prob p=1 := by
  unfold prob;rw [s.agree (g:=fun _ => 1) (fun a m => ite_eq_left (h a m)),s.const]

theorem prob_nn (p : A → Bool) : 0 ≤ s.prob p ∧ s.prob p ≤ 1 := by
  unfold prob
  constructor
  · apply Rat.le_trans (show 0 ≤ s.avg (fun _ => 0) by rw [s.const];exact Rat.le_refl)
    apply s.mono;intro a _;split <;> grind
  · apply Rat.le_trans _ (show s.avg (fun _ => 1) ≤ 1 by rw [s.const];exact Rat.le_refl)
    apply s.mono;intro a _;split <;> grind

theorem weighted (p : A → Bool) (c : Rat) :
    s.avg (fun a => if p a then c else 0) = s.prob p*c := by
  unfold prob;rw [←s.scale];apply s.agree;intro a _;split <;> grind

theorem events (l : List B) (p : A → B → Bool) (f : B → Rat) :
    s.avg (fun a => sumOn l (fun b => if p a b then f b else 0)) =
      sumOn l (fun b => s.prob (fun a => p a b) * f b) := by
  rw [s.sum];apply sumOn_congr;intro b _;exact s.weighted .. 

theorem two_steps {P : Type} (t : A → Mix P) (p : A → P → Bool)
    (a : A → Bool) (c : Rat)
    (h : ∀ i ∈ s.rows, (t i).prob (p i) ≤ if a i then c else 0) :
    s.avg (fun i => (t i).prob (p i)) ≤ s.prob a*c := by
  rw [←s.weighted]
  exact s.mono h

end Mix
end Offline2087
