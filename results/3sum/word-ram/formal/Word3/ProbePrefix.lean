import Word3.ProbeTail
import Word3.RankRun

/-! The common high and band maps are the actual middle plan. A pair
of additive coordinate identifications just regroups its coordinates.
The bucket test supplies all three bounds without any promise on the input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Probe
open Finset
open scoped Classical

structure Split (p h l d : ℕ) (F D : Type) [AddCommGroup F] [AddCommGroup D] where
  high : Rank.Dig p h ≃+ (Direct p d × F)
  band : Rank.Dig p l ≃+ D

variable {α F D : Type} [AddCommGroup F] [AddCommGroup D] [DecidableEq F] [DecidableEq D]
    {p m n d v h l K B : ℕ} [Fact p.Prime] (E : Split p h l d F D)

def packed (P : Rank.Plan p m h l) : Prefix p m d F D where
  toFun x := ((E.high (P.high x)).1,(E.high (P.high x)).2,E.band (P.low x))
  map_zero' := by simp
  map_add' x y := by simp

omit [DecidableEq F] [DecidableEq D] in
theorem packed_eq (P : Rank.Plan p m h l) (u v : Rank.Dig p m) :
    packed E P u = packed E P v ↔ P.full u = P.full v := by
  change ((E.high (P.high u)).1,(E.high (P.high u)).2,E.band (P.low u)) =
    ((E.high (P.high v)).1,(E.high (P.high v)).2,E.band (P.low v)) ↔ _
  simp only [Prod.mk.injEq,E.band.injective.eq_iff]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact Prod.ext (E.high.injective (Prod.ext h1 h2)) h3
  · intro e
    have he : P.high u = P.high v := congrArg Prod.fst e
    have he' : P.low u = P.low v := congrArg Prod.snd e
    rw [he,he']
    exact ⟨rfl,rfl,rfl⟩

theorem cap_from_score (P : Rank.Plan p m h l) (s : Finset α) (x : α → Rank.Dig p m)
    (y : Rank.Dig p m →ₗ[ZMod p] Rank.Dig p v)
    (hx : Set.InjOn x ↑s) (hk : 0 < K) (hc : Rank.bScore s x (P.full ∘ x) K ≤ B^K) :
    Caps s (labelOf (packed E P) y ∘ x) (p^K+B) := by
  intro e
  let r := (E.high.symm (e.1,e.2.1), E.band.symm e.2.2)
  have ht := Rank.bucket_length_le hx (P.full ∘ x) r hk hc
  have he : ∀ a, packed E P (x a) = e → P.full (x a) = r := by
    intro a h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun t => t.2.1) h
    have hi : E.high (P.high (x a)) = (e.1,e.2.1) :=
      Prod.ext h1 h2
    have hl : E.band (P.low (x a)) = e.2.2 := congrArg (fun q => q.2.2) h
    exact Prod.ext (E.high.eq_symm_apply.mpr hi) (E.band.eq_symm_apply.mpr hl)
  exact (card_le_card fun a ha => mem_filter.mpr
    ⟨(mem_filter.mp ha).1,he a (mem_filter.mp ha).2⟩).trans ht

variable [DecidableEq α] (X : Rank.Data α p m)

def middle (K : ℕ) := packed E (X.middle K h l)

def enough (p m n h l K B : ℕ) : Prop :=
  8^(h+l)*p^(h+l)*Rank.initialB n m K ≤ B^K * p^((h+l)*K)

theorem middle_caps (y : Rank.Dig p m →ₗ[ZMod p] Rank.Dig p v)
    (hd : X.Valid) (hn : X.Sizes n) (hk : 0 < K) (hc : enough p m n h l K B) :
    let L := projected X (middle E X K) y
    Caps L.left L.x (p^K+B) ∧ Caps L.right L.y (p^K+B) ∧ Caps L.target L.z (p^K+B) := by
  let P := X.middle K h l
  have ht : X.bucket P K ≤ B^K := Nat.le_of_mul_le_mul_right
    (((Rank.Data.middle_bound hd hn hk h l).b).trans hc) (Nat.pow_pos (Fact.out : Nat.Prime p).pos)
  unfold Rank.Data.bucket at ht
  exact ⟨cap_from_score E P X.left X.x y hd.left hk (by omega),
    cap_from_score E P X.right X.y y hd.right hk (by omega),
    cap_from_score E P X.target X.z y hd.target hk (by omega)⟩

end Word3.Probe
