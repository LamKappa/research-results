import BOne.ChargedLayer

/-! Assemble a complete scaled numerator array. This includes
zero coefficients and charges their tests, too. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Layer
open Word3 Word3.Ram Word3.Transform BOne.Arrays BOne.Flag Shell Round
variable {α H E U C V K O W F : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C] [DecidableEq C]
    [Fintype H] [Fintype E] [Fintype U] [Fintype C] [Fintype F] [Nonempty F]
    [Field K] [AddCommGroup V] [Module K V] [Fintype V] [Fintype O]
    {J b k r : ℕ} {A : Kernel C F (·+·)} {B : Context α} {a c d N : α → ℕ}
    (R : Encoding (Pt H E U) W O (Grid V J)) (g : Change K V J)
    (L : Integral A) (S : Matrix H E U O V J b k r)
    (hb : b ≤ J)
variable {D : (x : α) → Inputs H E U C (dim J k a c x)}
    {P : (x : α) → Shift H E U C (dim J k a c x)}
    {z : Requests H E U (dim J k a c) N} {t : Colors C (dim J k a c) N}
    {i : (x : α) → Shape J (dim J k a c x)}

def denseSpace (F : Type) [Fintype F] (r : ℕ) (c d N : α → ℕ) :=
  sumSpace N (work F r c d N)

def denseTime (F : Type) [Fintype F] (J r : ℕ) (a c d N : α → ℕ) (x : α) :=
  (J+1)^d x * chargeAt F J r a c d N x

theorem layers (hr : 0 < r) (q : Fintype.card C ≤ Fintype.card F)
    (w : Width B a) (l : Width B c)
    (cap : ∀ x, Fintype.card (Fin k → X H E U J) ^ (a x+c x) ≤ r^c x)
    (h : Ready B L (dim J k a c) N D P z t) :
    Paid B (denseSpace F r c (dim J k a c) N) (denseTime F J r a c (dim J k a c) N)
      (M:=N) (fun x j => sumAll R g L S hb (a x) (c x) (D x) (P x) (z x j) (t x j)) := by
  let n := dim J k a c
  have p : Width B n := ((w.add l).right k).left J
  have jobs : Items B n (work F r c n N) (chargeAt F J r a c n N)
      (A:=Level J) (N:=N) (fun x i j =>
        value R g L S hb (a x) (c x) (D x) (P x) i (z x j) (t x j)) := by
    intro Y M π e j hj
    exact charged R g L S hb hr q (w.pull e) (l.pull e) (fun _ => cap _) (h.pull e) hj
  have hs (x : α) : N x ≤ work F r c n N x :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have ht (x : α) : N x ≤ chargeAt F J r a c n N x :=
    (Nat.le_add_left ..).trans (Nat.le_add_left ..)
  exact jobs.bound (Equiv.refl _) (Nat.succ_pos _) p h.n hs ht
    (fun _ => Nat.add_pos_left (Nat.succ_pos _) _)

end BOne.Layer
