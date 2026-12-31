import BOne.SecondTest
import BOne.MixedSum

/-! Enumerate precisely the observations of each active shift,
without charging the number of missing-bit completions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size BOne.Arrays
variable {p m : ℕ} [hp : Fact p.Prime] {X Y : Type} {B : Context X} {G : Context Y}
    {π : Y → X} {s : X → ℕ} {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}
open BOne.Screen BOne.Flag
variable {J b : ℕ} (T : Certificate p m J b)
    {t : X → ℕ}

open Finset
abbrev GAlphabet (p m J : ℕ) := Space J (Seven.length p m)
abbrev ShiftWord (p m J s : ℕ) := Fin s → GAlphabet p m J

theorem view_pos (d : GAlphabet p m J) : Nonempty (T.L.Views d) :=
  ⟨T.L.view d (0,fun _ => false)⟩

theorem view_width {n : ℕ} (d : ShiftWord p m J n) :
    Mixed.width T.L.Views d = (T.pane d).views := by
  rw [Certificate.pane,Windows.views_tensor]
  refine prod_congr rfl fun i _ => ?_
  unfold Layout.Views
  rw [Fintype.card_sigma]
  rfl

def observation {n : ℕ} (D : Seven.Data p m n) (P : Certificate.Dye p m n) (t : ℕ)
    (d : ShiftWord p m J n) (w : Looks T.L d) : ℤ :=
  if leftTest T.book D P (frontClip p m n t) (representative w) then 1 else 0

def atShift {n : ℕ} (D : Seven.Data p m n) (P : Certificate.Dye p m n) (t : ℕ)
    (d : ShiftWord p m J n) :=
  ∑ w, observation T D P t d w

theorem tally {n : ℕ} (D : Seven.Data p m n) (r : Scheme p m n) (t : ℕ) :
    (∑ d ∈ T.Active n, atShift T D (paintFront r) t d) = (scoreY T D r t:ℤ) := by
  let L := (contest T D).kept (evaluator p m n) r t
  have e : (scoreY T D r t:ℤ) =
      ∑ v : Visible T.L (T.Active n), if v ∈ L then (1:ℤ) else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    simp [scoreY,L]
  rw [e,Fintype.sum_sigma,←Finset.sum_attach (T.Active n)]
  refine sum_congr rfl fun d _ => sum_congr rfl fun w _ => ?_
  have equival : (⟨d,w⟩ : Visible T.L (T.Active n)) ∈ L ↔
      leftTest T.book D (paintFront r) (frontClip p m n t) (representative w) := by
    rw [Front.kept_iff]
    exact and_congr_right fun _ => receiver_at D (siteDigits p m n)
      (Seven.flatten p (colorBits*m) n) (Rank.menu p _ 2) r 0 t (Screen.decode T.book (representative w)).1
  unfold observation
  simp only [equival]

end BOne.Emitter
