import BOne.ViewRun

/-! The size of the reverse-view population in the front test is
computed by the same program family as the other scores. -/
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

def basis (n : ℕ) :=
  Fintype.card (Visible T.L (T.Active n) × (Fin n → E p m))

theorem basis_eq (n : ℕ) :
    basis T n = (∑ d ∈ T.Active n, (T.pane d).views)*Fintype.card (E p m)^n := by
  rw [basis,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Screen.visible_card T.book (T.Active n)]

def ambient (p m J n : ℕ) := Fintype.card (GAlphabet p m J)^n

theorem basis_run (w : Width B s)
    (gain : Access B s (fun x => Names.gain T.g (b*s x))) :
    Scalar B (fun _ => 1) (fun x => ambient p m J (s x)+1) (fun x => (basis T (s x):ℤ)) := by
  refine scalar (L:=fun x => ambient p m J (s x)) ?_
  intro Y G π e
  let term := fun y (d : ShiftWord p m J (s (π y))) =>
    if d ∈ T.Active (s (π y)) then ((T.pane d).views:ℤ) else 0
  have h : Access G (s ∘ π) term := by
    intro Z H ρ u i hi
    have q := e.chain u
    have a := active T (w.pull q) (gain.pull q) hi
    have l := Mixed.width_read T.L.Views (w.pull q) hi
    have j : NatFast H (fun z => (T.pane (i z)).views) :=
      l.change fun z => view_width T (i z)
    exact Ram.Fast.ite a j (.const H 0)
  have c := sum_grid (Fintype.equivFin _) Fintype.card_pos (w.pull e) h
  have t := (w.pull e).capacity (Fintype.card (E p m))
  refine Linear.change (c.mul (Ram.Fast.linear t _)) ?_
  intro y
  simp only [Function.comp_apply,term,basis_eq,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,←sum_filter,
    filter_mem_eq_inter,univ_inter]

include T in
theorem ambient_bound (s : ℕ) : ambient p m J s ≤ level p m s^(shiftBits+1) := by
  have h := Nat.pow_le_pow_left (space_range T.posJ T.slack.large).2 s
  exact h.trans_eq ((volume_pow (shiftBits+1) (Seven.length p m) s).trans (Plan.budget_eq p m s _))

theorem visits_bound (s : X → ℕ) (x : X) (large : 100 ≤ level p m (s x)) :
    visits T s x ≤ testCost p m s x := by
  let z := level p m (s x)
  have p₀ : 0 < z := by exact lt_of_lt_of_le (by decide : 0 < 100) large
  have h₁ : ∑ d ∈ T.Active (s x), (T.pane d).views ≤ z^timeBits :=
    (T.visible _).trans ((Plan.budget_eq p m (s x) _).le.trans
      (Nat.pow_le_pow_right p₀ (by decide : viewBits+3 ≤ timeBits)))
  have h₂ : (T.Active (s x)).card ≤ z^timeBits :=
    (T.count _).trans ((Plan.budget_eq p m (s x) _).le.trans
      (Nat.pow_le_pow_right p₀ (by decide : saveBits+2 ≤ timeBits)))
  have h₃ : ambient p m J (s x) ≤ z^timeBits :=
    (ambient_bound T _).trans (Nat.pow_le_pow_right p₀ (by decide : shiftBits+1 ≤ timeBits))
  have h₄ : 0 < z^timeBits := Nat.pow_pos p₀
  unfold visits
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  apply le_trans _ ((Nat.mul_le_mul_right (z^timeBits) large).trans_eq (pow_succ' ..).symm)
  unfold ambient at h₃
  omega

end BOne.Emitter
