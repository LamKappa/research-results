import BOne.JoinCounter
import BOne.Shadow

/-! A partial tail test is a complete dictionary count on
zero-filled tail digits. Both sides have the identical front map.
This also fixes the order of the actual tested menu. -/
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
open BOne.MenuCode
variable {r : (x : X) → TailScheme p m (s x)}
    {i : (x : X) → Fin (tailRows m (s x))}
    {j : (x : X) → Rank.Index p (pointLength m (s x)) 1}


def scoreTail {n : ℕ} (D : Seven.Data p m n) (r : TailScheme p m n) (t : ℕ) :=
  (Tail.survive (providers T.book (T.Active n) D (Emitter.frontOnly T D))
    (Screen.diff T.book (pointDigits p m n))
    (demand T.book D (Seven.flatten p (tailBits*m) n))
    (Rank.menu p (pointLength m n) 1) r t).card

def projected {n : ℕ} (D : Seven.Data p m n) (t : ℕ) :=
  projection D (lastClip p m n t)
def projectedPaint {n : ℕ} (P : Certificate.Dye p m n) (r : TailScheme p m n) (t : ℕ) :=
  restrictTail (paintTail P r) (lastClip p m n t)

theorem tail_count {n : ℕ} (D : Seven.Data p m n) (r : TailScheme p m n) (t : ℕ) :
    Join.score T (projected D t) (projectedPaint (Emitter.frontOnly T D) r t) =
      scoreTail T D r t := by
  rw [Join.score,Screen.counted,scoreTail,Screen.clipped_pool]
  let a := Seven.flatten p (tailBits*m) n
  have e := Screen.recode T.book (T.Active n) (projection D (Screen.take a t))
    (restrictTail (paintTail (Emitter.frontOnly T D) r) (Screen.take a t))
    a.symm.toAddMonoidHom a.symm.injective
  exact congrArg Finset.card e

theorem stable_probes {n : ℕ} (D : Seven.Data p m n) (r : TailScheme p m n) (t : ℕ) :
    Join.probes T (projected D t) (projectedPaint (Emitter.frontOnly T D) r t) =
      Join.probes T D (T.maps D) := rfl

theorem probe_bound (big : 400000000 ≤ digits p) (hm : 0 < m) {n : ℕ} (hn : 0 < n)
    (D : Seven.Data p m n) :
    Join.probes T D (T.maps D) ≤ level p m n^timeBits := by
  have h := (T.reads big hm hn D).2.1
  unfold Join.probes GridSite
  rw [Fintype.card_fun,Fintype.card_fin]
  exact h.trans ((Plan.budget_eq p m n _).le.trans
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2)) (by decide : probeBits ≤ timeBits)))

theorem project_read (h : Readable B p m s D) (v : NatFast B t) :
    Readable B p m s (fun x => projected (D x) (t x)) := by
  refine ⟨h.length,?_⟩
  intro Y G π e z a b
  obtain ⟨x,f,y,g,u,d,c₁,c₂⟩ := h.fields e z a b
  have n := e.nat h.length.read
  have w := e.nat v
  exact ⟨x,initials n w f,y,initials n w g,u,initials n w d,c₁,c₂⟩

theorem project_mark (w : Width B s) (p₀ : FrontMap B p m s P)
    (a : CodesT B p m s r) (v : NatFast B t) :
    Marked B p m s (fun x => projectedPaint (P x) (r x) (t x)) := by
  have k := from_tail w p₀ a
  refine ⟨⟨p₀.offset,fun y => p₀.linear y⟩,?_⟩
  intro Y G π e z h
  exact initials (e.nat w.read) (e.nat v) (k.last e z h)

end BOne.Emitter
