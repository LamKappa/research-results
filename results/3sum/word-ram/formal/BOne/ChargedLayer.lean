import BOne.LayerRun
import BOne.MultiplyIf
import BOne.ShellRead
import BOne.Assemble

/-! One complete signed layer including multiplier selection, both
branches and emission of all requested scaled entries. -/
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

def work (F : Type) [Fintype F] (r : ℕ) (c d N : α → ℕ) (x : α) :=
  N x+Prefix.buffers F r c d N x+1

def chargeAt (F : Type) [Fintype F] (J r : ℕ) (a c d N : α → ℕ) (x : α) :=
  Shell.cost J d x + (Prefix.loaded F r a c d N x + N x)

def value (a c : ℕ) (D : Inputs H E U C (J*((a+c)*k)))
    (P : Shift H E U C (J*((a+c)*k))) (i : Shape J (J*((a+c)*k)))
    (z : Points H E U (J*((a+c)*k))) (t : Fin (J*((a+c)*k)) → C) :=
  if hi : coeff (b*(J*((a+c)*k))) i ≠ 0 then
    coeff (b*(J*((a+c)*k))) i * answer R g L S hb a c D P i hi z t
  else 0

theorem charged (hr : 0 < r) (q : Fintype.card C ≤ Fintype.card F)
    (w : Width B a) (l : Width B c)
    (cap : ∀ x, Fintype.card (Fin k → X H E U J) ^ (a x+c x) ≤ r^c x)
    (h : Ready B L (dim J k a c) N D P z t)
    (hi : Series B (N:=dim J k a c) i) :
    Paid B (work F r c (dim J k a c) N) (chargeAt F J r a c (dim J k a c) N) (M:=N)
      (fun x j => value R g L S hb (a x) (c x) (D x) (P x) (i x) (z x j) (t x j)) := by
  let n := dim J k a c
  have p : Width B n := ((w.add l).right k).left J
  have hb₀ : NatFast B (Prefix.buffers F r c n N) :=
    ((NatFast.const B 3).mul h.n).add ((NatFast.const B 13).mul
      ((l.capacity r).mul (p.capacity (Fintype.card F))))
  let mul := fun x => coeff (b*n x) (i x)
  let f := fun x (e : mul x ≠ 0) j =>
    answer R g L S hb (a x) (c x) (D x) (P x) (i x) e (z x j) (t x j)
  have e := B.enter (fun x => mul x ≠ 0)
  exact weighted_run (a:=mul) (f:=f) (T:=Prefix.loaded F r a c n N) h.n hb₀
    (coeff_read b p hi)
    (layer_run R g L S hb hr q (w.pull e) (l.pull e) (fun _ => cap _)
      (h.pull e) (hi.pull e) (fun x => x.property))

end BOne.Layer
