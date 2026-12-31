import BOne.GridTotal
import BOne.GridRows

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.GridLemma
open Word3 Word3.Ram BOne.Seven

/-! Direct finite Word RAM statement of B1 §2. The arity is the
exact output count, all queries are in the same store, and the
clock includes loading, workspace clearing and output readout. -/
variable {κ p m J b w s : ℕ} [Fact p.Prime] {T : Size.Parameters κ p m J b}

def Solves (p m : ℕ) [Fact p.Prime] :=
  ∀ w : ℕ, ∃ (stride : ℕ) (c : Code) (u : ℕ) (A B : ℝ),
    0 < stride ∧ 0 < u ∧ 0 < A ∧ 0 < B ∧
    ∀ s : ℕ, 0 < s → stride ∣ s → ∀ d : Seven.Data p m s, Weights d w →
      let N := Size.largest p m s
      ∃ y S t, c.size ≤ limit N u ∧ S ≤ limit N u ∧ lane p m s ≤ limit N u ∧
        limit N u ≤ 2^(((N+2).log2+1)*u) ∧ Ram.Fits (limit N u) (tape d) ∧
        Ram.Run (tape d) (lane p m s) S (limit N u) c Word3.zero y t ∧
        N + Emitter.card p m s ≤ S ∧
        (Emitter.card p m s)^unit = N^memBits ∧ Answers d y ∧
        (Grid.cost p m s S t : ℝ) ≤ A*(N:ℝ)^((18157961:ℝ)/10000000) ∧
        (S:ℝ) ≤ B*(N:ℝ)^((16288231:ℝ)/10000000)

theorem of_plan (A : Size.Plan T) : Solves p m := by
  intro w
  obtain ⟨c,u,v,k,h⟩ := Grid.compile A w
  let htime := factor (Grid.coefficient k^10000000) 18157961 10000000
  let two : ℕ := 2
  let hspace := factor (two^10000000) 16288231 10000000
  let d := c.size+v+w+11
  refine ⟨A.stride*(u+1),c,d,htime,hspace,Nat.mul_pos A.stride_pos (Nat.succ_pos _),
    Nat.succ_pos _,factor_pos ..,factor_pos ..,?_⟩
  intro s hs hdiv D hw N
  let x : Grid A w := ⟨s,hs,dvd_trans (dvd_mul_right ..) hdiv,D,hw⟩
  have h1 : u ≤ x.reps := ((Nat.le_succ u).trans
    (Nat.le_mul_of_pos_left _ A.stride_pos)).trans (Nat.le_of_dvd hs hdiv)
  obtain ⟨pc,pi,pt,hx⟩ := x.boot c (v:=v) (d:=d) le_rfl h1
  obtain ⟨y,t,run,ht,_,_,ok⟩ := h hx
  refine ⟨y,x.words,t,pc,hx.short,pi,word_width _ _,pt,run,
    Nat.add_le_add le_rfl x.output_le,x.exact_card,installed ok,?_,?_⟩
  · have ht' := Grid.transfer (x.paid ht) x.bpos x.range.1 Grid.exponent_gap.1 (by decide)
    rw [Nat.cast_ofNat,Nat.cast_ofNat] at ht'
    exact ht'
  have hs' := Grid.transfer (C:=two) x.words_le x.bpos x.range.1 Grid.exponent_gap.2 (by decide)
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at hs'
  exact hs'

end BOne.GridLemma
