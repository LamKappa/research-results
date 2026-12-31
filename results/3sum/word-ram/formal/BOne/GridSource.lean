import BOne.GridTape
import BOne.GridProgram

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.GridLemma
open Word3 Word3.Ram BOne.Seven

/-! The clock is expressed in the true grid size. The scratch
prefix and output band are part of the allocated workspace. -/
variable {κ p m J b w s : ℕ} [Fact p.Prime] {T : Size.Parameters κ p m J b}
open Emitter
def Weights (d : Seven.Data p m s) (w : ℕ) :=
  ∀ z, (d.A z).natAbs ≤ (Size.largest p m s+2)^w ∧
       (d.B z).natAbs ≤ (Size.largest p m s+2)^w

theorem code_bound {a : ℕ} (ha : a ≤ unit) (v : Fin s → Binary.Dg p (a*m)) :
    (number v : ℤ).natAbs ≤ Size.largest p m s := by
  have h : number v < Fintype.card (Binary.Dg p (a*m))^s :=
    (Numbering.vectors (Fintype.equivFin _) s v).isLt
  rw [Int.natAbs_natCast]
  simp only [Binary.Dg,Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
  refine h.le.trans ?_
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul_right s (Nat.mul_le_mul_right m ha))

theorem row_bound (d : Seven.Data p m s) (hw : Weights d w) (z : PairSite p m s)
    (j : ℕ) : (row d z j).natAbs ≤ (Size.largest p m s+2)^(w+1) := by
  have hn : Size.largest p m s ≤ (Size.largest p m s+2)^(w+1) :=
    (Nat.le_add_right ..).trans (Nat.le_self_pow (Nat.succ_ne_zero w) _)
  have h1 := code_bound (p:=p) (m:=m) (s:=s) (show colorBits ≤ unit by decide)
  have h2 := code_bound (p:=p) (m:=m) (s:=s) (show tailBits ≤ unit by decide)
  have he := raised (size_two (Size.largest p m s)) (Nat.le_succ w)
  match j with
  | 0 => exact (h1 (d.F z).1).trans hn
  | 1 => exact (h2 (d.F z).2).trans hn
  | 2 => exact (h1 (d.G z).1).trans hn
  | 3 => exact (h2 (d.G z).2).trans hn
  | 4 => exact (h1 (d.D z).1).trans hn
  | 5 => exact (h2 (d.D z).2).trans hn
  | 6 => exact (hw z).1.trans he
  | j+7 => exact (hw z).2.trans he

structure Grid (A : Size.Plan T) (w : ℕ) where
  reps : ℕ
  pos : 0 < reps
  align : A.stride ∣ reps
  data : Seven.Data p m reps
  weights : Weights data w

variable {A : Size.Plan T}
namespace Grid
variable (x : Grid A w)
def N := Size.largest p m x.reps
def base := Size.level p m x.reps
def room := x.base^(memBits+3)
def words := x.N+x.room
def budget := x.base^(timeBits+5)
def input := lane p m x.reps

theorem lower : 2^x.reps ≤ x.N := (grid_min (Fact.out : p.Prime) T.positive x.pos).1
theorem enough : x.reps ≤ x.N := Nat.lt_two_pow_self.le.trans x.lower

theorem short : Ram.Fits ((x.N+2)^(w+1)) (tape x.data) := by
  intro i
  cases i with
  | zero =>
    rw [tape,Int.natAbs_natCast]
    exact x.enough.trans ((Nat.le_add_right ..).trans (Nat.le_self_pow (Nat.succ_ne_zero w) _))
  | succ i =>
    rw [tape]
    split
    · exact row_bound _ x.weights _ _
    exact Nat.zero_le _

def context (A : Size.Plan T) (w : ℕ) : Context (Grid A w) where
  n := N
  first := 0
  fence := N
  ready x D _ := D.input=tape x.data ∧ D.length=x.input ∧ x.words ≤ D.words
  stable h _ := h

theorem free (A : Size.Plan T) (w : ℕ) : Fill.Free (context A w) N room :=
  ⟨fun h => ⟨le_rfl,h.2.2⟩,fun h _ => h⟩

end Grid

end BOne.GridLemma
