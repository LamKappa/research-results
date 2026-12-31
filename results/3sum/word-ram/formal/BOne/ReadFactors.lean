import BOne.LookupPaid
import BOne.ChunkOrder

/-! Physical access to both operands and all requests of a layer.
The operands may be nonseparable in both the site and frequency. -/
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

abbrev dim (J k : ℕ) (a c : α → ℕ) (x : α) := J*((a x+c x)*k)
abbrev Requests (H E U : Type) (d N : α → ℕ) := (x : α) → Fin (N x) → Points H E U (d x)
abbrev Colors (C : Type) (d N : α → ℕ) := (x : α) → Fin (N x) → Fin (d x) → C

structure Ready (B : Context α) (L : Integral A) (d N : α → ℕ)
    (D : (x : α) → Inputs H E U C (d x)) (P : (x : α) → Shift H E U C (d x))
    (z : Requests H E U d N) (t : Colors C d N) : Prop where
  n : NatFast B N
  left : BiRead B d d (fun x w j => L.left (D x) (P x) w (axis j))
  right : BiRead B d d (fun x w j => L.right (D x) (P x) w (axis j))
  points : AtSeries B N d (fun x i => BOne.points (d x) (z x i))
  colors : AtSeries B N d t

variable {L}
omit [Fintype H] [Fintype E] [Fintype U] [Fintype C] [Nonempty F] in
theorem Ready.pull {D : (x : α) → Inputs H E U C (d x)} {P : (x : α) → Shift H E U C (d x)}
    {z : Requests H E U d N} {t : Colors C d N}
    (h : Ready B L d N D P z t) {Y : Type} {G : Context Y} {π : Y → α} (e : Embeds G B π) :
    Ready G L (d ∘ π) (N ∘ π) (fun y => D (π y)) (fun y => P (π y))
      (fun y => z (π y)) (fun y => t (π y)) :=
  ⟨e.nat h.n,h.left.pull e,h.right.pull e,h.points.pull e,h.colors.pull e⟩

omit [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [Fintype F] [Nonempty F] in
theorem order {m : α → ℕ}
    {i : (x : α) → Shape J (J*m x)} (w : Width B m)
    (h : Series B (N:=fun x => J*m x) i)
    {p : (x : α) → (Fin (J*m x) → F) → Long H E U (J*m x) → ℤ}
    (u : BiRead B (fun x => J*m x) (fun x => J*m x) (fun x y j => p x y (axis j))) :
    BiRead B (fun x => J*m x) m (fun x y => p x y ∘ (arrange (i x)).symm) := by
  intro Y G π e a b ha hb
  exact u e a _ ha (outof (J:=J) (w.pull e) (h.pull e) hb)

end BOne.Layer
