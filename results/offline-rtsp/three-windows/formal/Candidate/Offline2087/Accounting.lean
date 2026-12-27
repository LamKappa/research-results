import Candidate.Offline2087.Fill

namespace Offline2087.Distribution
open OnlineRTSP OnlineRTSP.Network
variable {A : Type} {l : Table A} {t : Rat}
def bit (p : Bool) : Rat := if p then 1 else 0
theorem le_one (p : Bool) : 0 ≤ bit p ∧ bit p ≤ 1 := by unfold bit;split <;> grind

variable (p : A → Bool) (f : A → A)

theorem normalized_fill (u : normalized l) :
    normalized (fill p f t l) := ⟨positive_fill _ _ _ _ u.1,(total_fill ..).trans u.2⟩

theorem score_fill (n : positive l) (u : 0≤t) (g : A → Rat) (c : Rat)
    (gain : ∀ a ∈ l, p a.1=true → g (f a.1) ≤ g a.1+c) :
    score (fill p f t l) g ≤ score l g + min t (mass l p)*c := by
  induction l generalizing t with
  | nil =>
    change (0:Rat) ≤ 0+min t 0*c
    rw [show min t 0=0 by grind];grind
  | cons b l ih =>
    obtain ⟨a,w⟩ := b
    have x : 0<w := n _ (.head _)
    have small := fun v m => gain v (.tail _ m)
    have pos : positive l := fun _ m => n _ (.tail _ m)
    have m := mass_nn pos p
    change score _ _ ≤ w*g a+score l g + min t ((if p a then w else 0)+mass l p)*c
    rw [fill];split
    · next q =>
      have z : min t ((if p a then w else 0)+mass l p)=0 := by split <;> grind
      rw [z]
      change w*g a+score l g ≤ _
      grind
    · next q =>
      split
      · next e =>
        have a₁ : g (f a) ≤ g a+c := gain _ (.head _) e
        split
        · next b =>
          have bound := ih pos (by grind : 0≤t-w) small
          have z : min t (w+mass l p)=w+min (t-w) (mass l p) := by grind
          rw [z]
          have h := Rat.mul_le_mul_of_nonneg_left a₁ (Rat.le_of_lt x)
          change w*g (f a)+score (fill p f (t-w) l) g ≤ _
          grind
        · have h := Rat.mul_le_mul_of_nonneg_left a₁ u
          rw [show min t (w+mass l p)=t by grind]
          change t*g (f a)+((w-t)*g a+score l g) ≤ _
          grind
      · rw [Rat.zero_add]
        have h := ih pos u small
        change w*g a + score (fill p f t l) g ≤ _
        grind

theorem score_reverse (n : positive l) (u : 0≤t) (g : A → Rat) (c : Rat)
    (gain : ∀ a ∈ l, p a.1=true → g a.1+c ≤ g (f a.1)) :
    score l g + min t (mass l p)*c ≤ score (fill p f t l) g := by
  have z := score_fill p f n u (fun a => -g a) (-c)
    (fun a h k => by have := gain a h k;grind)
  rw [score_neg,score_neg] at z;grind

theorem fill_bound (n : positive l) (u : 0≤t) (test : A → Bool) :
    mass (fill p f t l) test ≤ mass l test + t := by
  have z := score_fill p f n u (fun a => bit (test a)) 1 (fun a _ _ => by
    have := le_one (test (f a.1));have := le_one (test a.1);grind)
  rw [mass_score,mass_score]
  unfold bit at z;grind

theorem kept (n : positive l) (u : 0≤t) (test : A → Bool)
    (same : ∀ a ∈ l, p a.1=true → test a.1=true → test (f a.1)=true) :
    mass l test ≤ mass (fill p f t l) test := by
  have z := score_reverse p f n u (fun a => bit (test a)) 0
    (fun a h k => by have := same a h k;unfold bit;grind)
  rw [mass_score,mass_score]
  unfold bit at z;grind

theorem no_more (n : positive l) (u : 0≤t) (test : A → Bool)
    (same : ∀ a ∈ l, p a.1=true → test (f a.1)=true → test a.1=true) :
    mass (fill p f t l) test ≤ mass l test := by
  have z := score_fill p f n u (fun a => bit (test a)) 0
    (fun a h k => by have := same a h k;unfold bit;grind)
  rw [mass_score,mass_score];unfold bit at z;grind

theorem equal (n : positive l) (u : 0≤t) (test : A → Bool)
    (same : ∀ a ∈ l, p a.1=true → test (f a.1)=test a.1) :
    mass (fill p f t l) test=mass l test :=
  Rat.le_antisymm (no_more p f n u test (fun x m h z => (same x m h).symm.trans z))
    (kept p f n u test (fun x m h z => (same x m h).trans z))

theorem lost (n : positive l) (u : 0≤t)
    (never : ∀ a ∈ l, p a.1=true → p (f a.1)=false) :
    mass (fill p f t l) p ≤ mass l p - min t (mass l p) := by
  have z := score_fill p f n u (fun a => bit (p a)) (-1)
    (fun a h k => by rw [bit,bit,never _ h k,k];decide +kernel)
  rw [mass_score (fill ..),mass_score l]
  unfold bit at z
  change _ ≤ _ - min t (score l (fun a => if p a then 1 else 0))
  rw [mass_score l] at z
  grind

theorem won (n : positive l) (u : 0≤t) (test : A → Bool)
    (flip : ∀ a ∈ l, p a.1=true → test a.1=false ∧ test (f a.1)=true) :
    mass l test + min t (mass l p) ≤ mass (fill p f t l) test := by
  have z := score_reverse p f n u (fun a => bit (test a)) 1
    (fun a h k => by obtain ⟨x,y⟩ := flip a h k;rw [bit,bit,x,y];decide +kernel)
  rw [mass_score l test,mass_score _ test]
  unfold bit at z;grind

end Offline2087.Distribution
