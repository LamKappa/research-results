import BOne.ReadFactors

/-! Every requested point of one nonzero layer. The charges include
the conversion of the input sites and all output addresses into
cyclically balanced chunks. -/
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

theorem layer_run (hr : 0 < r) (q : Fintype.card C ≤ Fintype.card F)
    (w : Width B a) (l : Width B c)
    (cap : ∀ x, Fintype.card (Fin k → X H E U J) ^ (a x+c x) ≤ r^c x)
    (h : Ready B L (dim J k a c) N D P z t)
    (hi : Series B (N:=dim J k a c) i)
    (ne : ∀ x, coeff (b*dim J k a c x) (i x) ≠ 0) :
    Paid B (Prefix.buffers F r c (dim J k a c) N) (Prefix.loaded F r a c (dim J k a c) N)
      (M:=N) (fun x j => answer R g L S hb (a x) (c x) (D x) (P x)
        (i x) (ne x) (z x j) (t x j)) := by
  have r₀ := (w.add l).right k
  have p : Width B (dim J k a c) := r₀.left J
  have hl := order (p:=fun x => L.left (D x) (P x)) r₀ hi h.left
  have hg := order (p:=fun x => L.right (D x) (P x)) r₀ hi h.right
  have o : AtSeries B N (fun x => (a x+c x)*k)
      (fun x j => readAt R g hb (i x) (ne x) (z x j)) := by
    intro Y M π e j hj
    exact Round.out R.names g hb (r₀.pull e) (hi.pull e)
      (fun y => ne (π y)) (h.points e j hj)
  exact queries S L hr q h.n w l p hl hg o h.colors cap

end BOne.Layer
