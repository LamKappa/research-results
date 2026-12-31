import BOne.GridAccess
import BOne.GridPowers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.GridLemma
open Word3 Word3.Ram BOne.Seven

/-! A concrete call from the raw tape and an all-zero workspace.
The workspace requirement has no parameter depending on the colors. -/
variable {κ p m J b w s : ℕ} [Fact p.Prime] {T : Size.Parameters κ p m J b}
open Emitter
namespace Grid
variable {A : Size.Plan T}
open BOne.Arrays
variable (A : Size.Plan T) (w : ℕ)

def done (x : Grid A w) (D : Device) (u y : Store) :=
  Arrays.Done (context A w) N room (N:=Size.Plan.widthAt p m reps)
    (fun x => Emitter.raw x.data) x D u y

theorem compile : Does (context A w) budget (done A w) := by
  have ha (x : Grid A w) : ∃ n, x.reps=A.depth n := all_depths A x.align
  choose n hn using ha
  have h := A.evaluator (n:=n) (readable A w) hn (fun x => x.high) (fun x => x.pos)
  exact h.code.at_base (N_read A w) (free A w)

variable {A w}
theorem input_size (x : Grid A w) {d : ℕ} (h : 10 ≤ d) : x.input ≤ limit x.N d := by
  have he : 8 ≤ (x.N+2)^9 := (by decide : 8 ≤ (2:ℕ)^9).trans
    (Nat.pow_le_pow_left (size_two _) _)
  have hh : x.input ≤ 8*(x.N+2) := by
    change 8*x.N+1 ≤ _
    omega
  refine (hh.trans (Nat.mul_le_mul_right _ he)).trans ?_
  rw [←pow_succ]
  exact raised (size_two _) h

def machine (x : Grid A w) (d : ℕ) : Device := ⟨tape x.data,x.input,x.words,limit x.N d⟩

theorem boot (x : Grid A w) (c : Code) {u v d : ℕ}
    (hd : c.size+v+w+11 ≤ d) (hs : u ≤ x.reps) :
    c.size ≤ limit x.N d ∧ x.input ≤ limit x.N d ∧
    Ram.Fits (limit x.N d) (tape x.data) ∧ Init (context A w) x (x.machine d) Word3.zero u v := by
  refine ⟨(fixed (size_two x.N) c.size).trans (raised (size_two _) (by omega)),
    x.input_size (by omega),fun i => (x.short i).trans (raised (size_two _) (by omega)),
    ⟨⟨rfl,rfl,le_rfl⟩,hs.trans x.enough,Nat.le_add_right ..,?_,?_,fun _ => Nat.zero_le _⟩⟩
  · exact x.bounded.trans (raised (size_two _) (by omega))
  exact raised (size_two x.N) (by omega)

end Grid

end BOne.GridLemma
