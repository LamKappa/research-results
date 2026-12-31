import DD.Weave.Signed
import DD.Weave.Unary
import DD.Weave.Closure
namespace DD.Weave
open Finset Price Clock KSum Twig Early Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {t : BTree V} {w L ξ : ℝ} {n : Note}

theorem current (A : World V ι) (c : Site V) :
    retained A c.tree c.w =
      match info c.tree with
      | some y => spare A c y.source y.arm y.w
      | none => if Late.cherry c.tree then carryFee A c.tree else 0 := by
  cases c;rfl

theorem solo_fee {z : V} (x : Wire A c z t w) :
    retained A c.tree c.w = spare A c z t w := by
  rw [current,x.data]

theorem pair_ret (q : Late.cherry t) (A : World V ι) (w : ℝ) :
    retained A t w = carryFee A t := by
  obtain ⟨_,_,_,_,_,rfl⟩ := Late.cherry_eq q
  rfl

theorem no_info (h : A.Region t) {p : Post V} (c : info t = some p) :
    p.source ∈ A.U := by
  apply h.sub
  cases t with
  | tip => cases c
  | fork v i a j b =>
    cases i <;> cases j <;> simp [info] at c
    all_goals subst p; simp

theorem retained_nonneg (h : A.Region t) (w : ℝ) : 0 ≤ retained A t w := by
  cases t with
  | tip => exact le_rfl
  | fork v i a j b =>
    rw [retained]
    split
    · rename_i p eq
      have u := no_info h eq
      rw [spare];split
      · exact (Late.toll_bound _ _ _ _ _ _ u).nn
      · exact le_rfl
    · split
      · rename_i e
        have p := (Late.full_cherry h e).1
        exact mul_nonneg p (BTree.near_nonneg _ h.legal)
      · exact le_rfl

theorem origin {k : Tile.Kind} {g : ℝ} (l : g ≤ 0) (t : BTree V)
    (A : World V ι) (w : ℝ) :
    passage A k zero t w (w+t.near+g) =
    facePrice k zero t w + excess t.near w/10 + retained A t w -
      if k = .Z then massLow (A.rate t)*(slack t w/2) else 0 := by
  have z : max 0 (w+t.near+g-Late.near t w) = 0 := by
    unfold Late.near;rw [max_eq_left (by linarith)]
  cases k <;>
    simp [passage,chargeAt,bulkLoss,sendMore,held,pulse,entered,Tile.Kind.plain,
      token,zero,Tile.Role.need,Tile.Role.relay,Tile.Role.rate,Tile.Role.mid,Tile.Role.wide,
      Tile.Role.hi,Tile.Role.lo,Tile.Role.banded,Tile.Role.delay,Tile.Role.spare,Tile.Role.shut,
      Tile.Role.half,Tile.Role.factor,Tile.Role.odd,Tile.Role.fullCost,Tile.Role.third,Tile.Kind.last,z]
  all_goals ring

theorem root_base (h : A.Region t) (inn : Inner t) (p : InBand ξ)
    (hw : 0 ≤ w) (limit : 10*L ≤ 3*(w+t.near)) :
    outside t w L + L*mass A t ξ +
      (if Late.cherry t then Late.near t w/100 else 0) ≤ allowance A ξ t w L zero := by
  have x : 0 ≤ Late.near t w := Late.leg_nn h.legal hw
  have ll : L ≤ 3/10*Late.near t w := by unfold Late.near;linarith
  have lr : L ≤ Late.near t w := by linarith
  have rel := origin (k:=tag A ξ t) (g:=L-Late.near t w) (sub_nonpos.mpr lr) t A w
  rw [show w+t.near+(L-Late.near t w) = L by unfold Late.near;ring] at rel
  have m := phase_lower h ξ
  have n : 0 ≤ slack t w := le_max_left ..
  have y : slack t w ≤ Late.near t w :=
    (Late.slack_bound h.legal hw).trans (le_add_of_nonneg_left hw)
  have outer := mul_le_mul_of_nonneg_right lr m
  have h0 : 0 ≤ (mass A t ξ - A.extra t/3)*slack t w :=
    mul_nonneg (by
      have u := money_held h p
      unfold retainedRate at u
      linarith) n
  have hh := retained_nonneg h w
  have d0 := excess0 t.near w
  rw [allowance,ite_eq_left ((Late.inner_iff _).mpr inn),rel,pot,outside]
  change L*Price.h^2/2-Price.L*Late.near t w+Price.tau*slack t w -
    (Price.L+Price.tau)*max 0 (slack t w-L) + _ + _ ≤ _
  by_cases ch : Late.cherry t
  · rw [is_cherry ch,ite_eq_left ch]
    have q := Tile.cherry_root (r:=slack t w) x ll
    unfold Tile.netRoot at q
    change _ + _ + Late.near t w/100 ≤ _ + (Price.m*(Late.near t w+slack t w) +
     Price.cherry*(Late.near t w-slack t w) + excess t.near w/10 + retained A t w - 0)
    linarith only [q,outer,h0,hh,d0]
  rw [ite_eq_right ch]
  have eff : massLow (A.rate t) ≤ δ₃ := min_le_right ..
  have nz : 0 ≤ δ₃ := by norm_num [δ₃,s]
  rw [major_tag _ _ inn ch]
  split
  · have q := Tile.root_ok 0 (.inl rfl) n y ll
    change _ + _ + 0 ≤ _ + (Tile.price 0 (Late.near t w) (slack t w) + 0 +
        excess t.near w/10 + retained A t w - 0)
    unfold Tile.netRoot at q
    linarith only [q,outer,h0,hh,d0,mul_nonneg nz n]
  · have q := Tile.root_ok 22 (.inr rfl) n y ll
    change _ + _ + 0 ≤ _ + (Tile.price 22 (Late.near t w) (slack t w) + 0 +
        excess t.near w/10 + retained A t w - massLow (A.rate t)*(slack t w/2))
    unfold Tile.netRoot at q
    linarith only [q,outer,h0,hh,d0,mul_le_mul_of_nonneg_right eff n]

end
end DD.Weave
