import RP.Tempo.Compiler
import RP.Tempo.Public

namespace Tempo.Matrix.Input
open QCode Finset Tickets
def raw (a : Input) := Bin.enc a.supply
def physical (a : Input) := a.raw.wire
def emitted (a : Input) (L : List (Page (Fin a.n) (Fin a.d))) :=
  (Bin.enc (word L)).wire

theorem faithful (a : Input) : Function.Injective a.emitted :=
  fun _ _ h => QCode.sep (Bin.inj_wire h)

theorem faithful_input {n d : ℕ} (r t : Fin n → RSF.Mask (Fin d))
    (h : (Input.mk n d r).physical=(Input.mk n d t).physical) : r=t :=
  same_entries _ _ (Bin.inj_wire h)

theorem input_lower (a : Input) : a.n+a.d ≤ a.physical.length := by
  have hl : a.n ≤ room .limbs a.rows := by
    have hh := room.count .limbs a.rows.serial
    rw [length_serial,rows,card_univ,Fintype.card_fin] at hh
    exact hh
  have hr : a.d ≤ room .limbs (columns a.rows a.entry) := by
    have hh : a.d ≤ (columns a.rows a.entry).card := by
      have h0 := card_image_le (s:=columns a.rows a.entry) (f:=Prod.fst)
      rw [all_cols,card_univ,Fintype.card_fin] at h0
      exact h0
    exact hh.trans ((length_serial _).ge.trans (room.count .limbs _))
  have hm : a.n+a.d ≤ Scale.limbs.size a.supply :=
    (Nat.add_le_add hl hr).trans ((Nat.le_add_left ..).trans_eq (Scale.pairing ..).symm)
  apply (hm.trans (Bin.amount_word _)).trans
  rw [physical,Bin.Cell.length]
  exact Nat.le_succ _

theorem input_upper :
    Small extent (fun a => a.physical.length) := by
  have ht := ((Small.const _ 6).mul initial_small).add (Small.const _ 1)
  apply ht.mono
  intro a
  rw [physical,Bin.Cell.length]
  have he : a.raw.size ≤ 3*a.initialBudget :=
    (Bin.size_word a.supply).trans (Nat.mul_le_mul_left _ (a.substance _))
  omega

theorem bit_program (k d : ℕ) :
    ∃ c : Bin.Code, ∃ e : ℕ, ∀ a : Input,
      (c.run a.raw).1.wire=a.emitted (result k d a) ∧
      (c.run a.raw).2 ≤ (a.n+a.d+2)^e ∧
      (c.run a.raw).2 ≤ (a.physical.length+2)^e := by
  obtain ⟨c,e,he⟩ := Bin.compiled (Matrix.display .limbs rows entry k d).use
  have h₁ := initial_small.mono (g:=fun a => Scale.limbs.size a.supply)
    (fun a => a.substance .limbs)
  obtain ⟨t,ht⟩ := (h₁.add (Small.const _ 2)).pow e
  refine ⟨c,t,fun a => ⟨congrArg Bin.Cell.wire (he a).1,?_⟩⟩
  have hc : (c.run a.raw).2 ≤ (a.n+a.d+2)^t := (he a).2.trans (ht a)
  exact ⟨hc,hc.trans (Nat.pow_le_pow_left (Nat.add_le_add_right a.input_lower 2) _)⟩

/-- A uniform deterministic binary tree transducer. All paid work for an
actual input is its execution cost. The witnesses, size, and loss refer
to exactly the pages of the output stream with their original names. -/
theorem bit_menu (k : ℕ) {δ : ℚ} (hd : 0<δ) :
    ∃ d : ℕ, ∃ p : Bin.Code, ∃ e : ℕ, 0<d ∧ (1:ℚ)/d ≤ δ ∧
      ∀ a : Input, a.Promised k →
       let run := p.run a.raw
       run.2 ≤ (a.n+a.d+2)^e ∧ run.2 ≤ (a.physical.length+2)^e ∧
       ∃ L : List (Page (Fin a.n) (Fin a.d)),run.1.wire=a.emitted L ∧
         L=result k d a ∧ a.Valid k d L ∧
         ∀ i,lost L i ≤ δ*L.length := by
  obtain ⟨d,h1,h2⟩ := error_choice δ hd
  obtain ⟨p,e,he⟩ := bit_program k d
  refine ⟨d,p,e,h1,h2,fun a hp =>
    ⟨(he a).2.1,(he a).2.2,_,(he a).1,rfl,a.valid hp h1,?_⟩⟩
  intro i
  apply ((a.valid hp h1).2.1 i).trans
  rw [div_eq_mul_one_div,mul_comm δ]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

end Tempo.Matrix.Input
