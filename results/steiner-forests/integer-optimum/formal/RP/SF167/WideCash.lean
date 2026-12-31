import RP.SF167.DuoService
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}
variable (D₀ : Comparison a cfg) (key : Mask D → D)


def wideFee (g : Net V E D) (P F : Finset E) (b : Occ V E) :=
  if nc g P F b=weight g F b then r/3 else 0
theorem wide_raw (hn : 3 ≤ nc g P F b) :
    B.raw (letter g b) b = Price.w+((weight g F b:ℚ)-2)*Price.C +
      (wideFee g P F b-B.s (letter g b))*B.v (letter g b)+B.move (letter g b) := by
  have hh : (owners g P F (letter g b)).card≠2 :=
    Ne.symm (show 2<nc g P F b from hn).ne
  simp only [raw,norm,refundPart,splitPart,held,hh,ite_false,sub_zero,zero_mul,add_zero,wideFee]
  split <;> ring

theorem three_raw (hn : nc g P F b=3) (hw : weight g F b=3) :
    B.raw (letter g b) b =
      Price.w+Price.C+(r/3-B.s (letter g b))*B.v (letter g b)+B.move (letter g b) := by
  rw [B.wide_raw hn.ge,wideFee,hw,hn,ite_eq_left rfl,Nat.cast_ofNat]
  ring

omit [Fintype E] [DecidableEq D] in
theorem triple_counts (a : Scene g P F h Y T) (hb : b ∈ book g T) (hn : nc g P F b=3) :
    m₀ g P F b∈[0,1,2,3] ∧ 2-m₀ g P F b≤u₀ a b ∧
    (if m₀ g P F b<3 then 2*Price.K/3 else (0:ℚ)) ≥ futureCap a b := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := site_counts a hb
  refine ⟨by simp only [List.mem_cons,List.not_mem_nil,or_false];omega,by omega,?_⟩
  change _ ≥ 2*(e₀ a b:ℚ)*Price.K/3
  split
  · have hh : (e₀ a b:ℚ)≤1 := by exact_mod_cast h₂
    linarith only [mul_le_mul_of_nonneg_right hh Price.c0.le]
  rw [show e₀ a b=0 by omega];norm_num

omit [Fintype E] [DecidableEq D] tune in
theorem at_three_base (hn : nc g P F b=3) :
    baseline g P F b=Price.a*((m₀ g P F b:ℚ)+6)/9 := by
  rw [baseline,hn,Nat.cast_ofNat];ring

theorem three_liability (hb : b ∈ book g T) (hn : nc g P F b=3) (hw : weight g F b=3)
    (hk : a.known (letter g b)) :
    Price.threeCost (B.s (letter g b)) (m₀ g P F b) ≤ B.raw (letter g b) b := by
  have hi : letter g b ∈ g.labels P h := listed a.clock hb
  have hm : mixed g P F (letter g b) := (by decide : 1<3).trans_eq hn.symm
  have he := (B.price_ok hi).triple.1 _ (triple_counts a hb hn).1
  rw [B.three_raw hn hw,B.loan_yes hm hk,v]
  dsimp only [Price.point] at he
  linarith only [he]

theorem three_known (hb : b ∈ book g T) (hn : nc g P F b=3)
    (hw : weight g F b=3) (hk : a.known (letter g b)) :
    B.claim b≤B.service D₀ (letter g b) b := by
  have hi : letter g b ∈ g.labels P h := listed a.clock hb
  have hm : mixed g P F (letter g b) := (by decide : 1<3).trans_eq hn.symm
  obtain ⟨_,hu,he⟩ := triple_counts a hb hn
  have hl := B.three_liability hb hn hw hk
  have hx := B.triple_collect hb hm hn hw
  rw [Price.threeCost] at hl
  have hs := (add_le_add_right (le_max_right _ _) _).trans hl
  have hy := (add_le_add_right (le_max_left _ _) _).trans hl
  rw [service]
  by_cases hstd : standard a b
  · rw [B.due_std hb hm hstd,at_three_base hn]
    have ht : B.earlyDue b≤futureCap a b := B.next_cap b
    linarith only [ht,he,hx,hs,B.ordinary_funds D₀ hb hstd,B.ready_ge (letter g b),arrived_nn a b]
  rw [B.due_odd hb hm hstd,B.total_ready hk]
  linarith only [hy,hx,B.carry_nn D₀ hi,B.extra_time_nn b,arrived_nn a b,
    mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr hu) Price.d0]

end Brief
end
end R67.Era.Season.Scene
