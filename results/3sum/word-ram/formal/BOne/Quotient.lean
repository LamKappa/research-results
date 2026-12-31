import BOne.PaintGrid

/-! Signed Euclidean division and construction of the denominator.
Both powers have fixed bases but variable, charged exponents. -/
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

omit [Fintype H] [Fintype E] [Fintype U] [Fintype C] [Nonempty F] [Fintype V] [Fintype O]
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup V] in
theorem den_read (w : Width B d) :
    NatFast B (fun x => denominator S L (d x)) := by
  have p := (w.right k).left J
  exact (w.capacity S.scale).mul (((p.capacity L.u).mul (p.capacity L.u)).mul (p.capacity L.v))

theorem ediv {f : α → ℤ} {v : α → ℕ} (a : Ram.Fast B f) (b : NatFast B v) :
    Ram.Fast B (fun x => f x / (v x:ℤ)) := by
  apply Ram.Fast.bin a b .div
  · intro x
    by_cases h : v x = 0 <;> simp [Op.eval,h]
  · exact a.word.of_le fun _ => Int.natAbs_ediv_le_natAbs _ _

variable {D : (x : α) → Inputs H E U C (dim J k a c x)}
    {P : (x : α) → Shift H E U C (dim J k a c x)}
    {z : Requests H E U (dim J k a c) N} {t : Colors C (dim J k a c) N}
    {i : (x : α) → Shape J (dim J k a c x)}

def quotient {s h : ℕ} (D : Inputs H E U C (J*((s+h)*k))) (P : Shift H E U C (J*((s+h)*k)))
    (z : Points H E U (J*((s+h)*k))) (t : Fin (J*((s+h)*k)) → C) :=
  sumAll R g L S hb s h D P z t / (denominator S L (s+h):ℤ)

theorem normalized (hr : 0 < r) (q : Fintype.card C ≤ Fintype.card F)
    (w : Width B a) (l : Width B c)
    (cap : ∀ x, Fintype.card (Fin k → X H E U J) ^ (a x+c x) ≤ r^c x)
    (h : Ready B L (dim J k a c) N D P z t) :
    Paid B (fun x => N x + denseSpace F r c (dim J k a c) N x)
      (fun x => denseTime F J r a c (dim J k a c) N x + N x) (M:=N)
      (fun x j => quotient R g L S hb (s:=a x) (h:=c x) (D x) (P x) (z x j) (t x j)) := by
  have v := layers R g L S hb hr q w l cap h
  have y := den_read L S (w.add l)
  refine v.map h.n ?_
  intro Y E π e data Z G ρ u i hi
  exact ediv (data u i hi) ((e.chain u).nat y)

end BOne.Layer
