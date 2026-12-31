import Word3.LinkHostCall
import Mathlib.Tactic.IntervalCases

/-! A protected prefix for both indicator and terminal calls. Relocation
touches the low registers 0 to 8. Save 5 to 8 in the permitted four
temporary locations, and restore them even after an empty computation.
The local read-only tape begins at word 9. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace BOne.Port
open Word3 Word3.Ram Word3.Ram.Relocate Word3.Probe.Link
variable {D : Device} {x y m : Store} {b h a s t : ℕ} {f : Code}

def copies : List (ℕ × ℕ) → Code
  | [] => .skip
  | (i,j)::l => .seq (.atom (.copy i j)) (copies l)

def after (x : Store) : List (ℕ × ℕ) → Store
  | [] => x
  | (i,j)::l => after (Ram.set x i (x j)) l

theorem copy_run (l : List (ℕ × ℕ)) (hw : Ram.Fits D.limit x)
    (h : ∀ r ∈ l, r.1 < D.words ∧ r.2 < D.words) :
    Run D.input D.length D.words D.limit (copies l) x (after x l) (1+17*l.length) := by
  induction l generalizing x with
  | nil => exact Run.skip
  | cons r l ih =>
    have e : Run D.input D.length D.words D.limit (.atom (.copy r.1 r.2)) x
        (Ram.set x r.1 (x r.2)) 16 := .atom (h _ List.mem_cons_self) (hw _)
    have z := e.seq (ih (e.safe hw) (fun i hi => h i (List.mem_cons_of_mem _ hi)))
    rw [List.length_cons,show 1+17*(l.length+1)=16+(1+17*l.length)+1 by omega]
    exact z

def up (h : ℕ) := [(14,5),(15,6),(16,7),(17,8),(0,h)]
def down := [(5,14),(6,15),(7,16),(8,17)]
def prep (h : ℕ) (x : Store) := after x (up h)
def line (h : ℕ) (x : Store) := Host.line (prep h x)
def invoke (h : ℕ) (f : Code) :=
  Code.seq (copies (up h)) (.seq (Host.translate f) (copies down))

theorem unchanged (hi : 22 ≤ a) : prep h x a = x a := by
  simp [prep,up,after,Ram.set,show a ≠ 0 by omega,show a ≠ 14 by omega,
    show a ≠ 15 by omega,show a ≠ 16 by omega,show a ≠ 17 by omega]

theorem pointer (hi : 22 ≤ h) : prep h x 0 = x h := by
  simp [prep,up,after,Ram.set,show h ≠ 14 by omega,show h ≠ 15 by omega,
    show h ≠ 16 by omega,show h ≠ 17 by omega]

theorem line_word (hi : 22 ≤ a) : line h x (a-9) = x a := by
  unfold line Host.line
  rw [Nat.add_sub_of_le (by omega),unchanged hi]

theorem above (hi : 9 ≤ a) : after y down a = y a := by
  simp [after,down,Ram.set,show a ≠ 5 by omega,show a ≠ 6 by omega,
    show a ≠ 7 by omega,show a ≠ 8 by omega]

theorem recover (same : ∀ a, 9 ≤ a → a < 18 → y a = prep h x a)
    (lo : 5 ≤ a) (hi : a < 14) : after y down a = x a := by
  interval_cases a <;> simp [after,down,Ram.set] <;>
    rw [same _ (by decide) (by decide)] <;> rfl

def Protected (b : ℕ) (x y : Store) :=
  (∀ a, 5 ≤ a → a < 14 → y a = x a) ∧ (∀ a, 22 ≤ a → a < b → y a = x a)

theorem execute (lo : 22 ≤ h) (hi : h < b) (hb : x h = b) (r : Area D b s)
    (hw : Ram.Fits D.limit x) (step : Run (line h x) (b-9) s D.limit f (view b x) m t) :
    Achieves D (invoke h f) x (32*t+157) fun z =>
      view b z = m ∧ Protected b x z ∧ (∀ i ≥ b+s, z i = x i) ∧ Ram.Fits D.limit z := by
  have hD := r.space
  have start : Run D.input D.length D.words D.limit (copies (up h)) x (prep h x) 86 := by
    refine copy_run (D:=D) (up h) hw ?_
    intro i hh
    simp only [up,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  have e : view b (prep h x) = view b x :=
    funext fun i => unchanged (by omega : 22 ≤ b+i)
  rw [←e] at step
  obtain ⟨y,u,q,hu,_,seen,keep,safe⟩ :=
    Host.call r ((pointer lo).trans hb) (start.safe hw) step
  have stop : Run D.input D.length D.words D.limit (copies down) y (after y down) 69 := by
    refine copy_run (D:=D) down safe ?_
    intro i hh
    simp only [down,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl <;> dsimp <;> omega
  refine ⟨_,_,start.seq (q.seq stop),by omega,?_,⟨?_,?_⟩,?_,stop.safe safe⟩
  · exact (funext fun i => above (y:=y) (by omega : 9 ≤ b+i) :
      view b (after y down) = view b y).trans seen
  · exact fun i l t => recover (h:=h) (fun a h₁ h₂ => keep a h₁ (.inl (by omega))) l t
  · intro i l v
    exact (above (by omega : 9 ≤ i)).trans ((keep _ (by omega) (.inl v)).trans (unchanged l))
  · intro i l
    exact (above (by omega : 9 ≤ i)).trans
      ((keep _ (by omega) (.inr l)).trans (unchanged (by omega)))

end BOne.Port
