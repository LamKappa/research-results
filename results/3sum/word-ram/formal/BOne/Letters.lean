import BOne.Certificate
import BOne.RoundRobin

/-! The output is a tagged disjoint union over layer shapes, not a
single selected layer. Every allowable tag is in the same local tensor.
This matters when different groups have different deficits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
open scoped Classical
namespace BOne
open Shell BOne.Flag Finset

namespace Round
abbrev Bounded (J b : ℕ) := {i : Shape J J // degree i ≤ (b+2)*J}
abbrev Letters (O V : Type) (J b : ℕ) :=
  Σ i : Bounded J b, Names.Keys (Fin J → O) V i.1

theorem card_letters (O V : Type) [Fintype O] [Fintype V] [Nonempty V] (J b : ℕ) :
    Fintype.card (Letters O V J b) ≤
      ((J+1) * (Fintype.card O * (Fintype.card V)^(b+2)))^J := by
  have hi : Fintype.card (Bounded J b) ≤ (J+1)^J :=
    (Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin])
  have step (i : Bounded J b) :
      Fintype.card (Names.Keys (Fin J → O) V i.1) ≤
        (Fintype.card O * Fintype.card V^(b+2))^J := by
    unfold Names.Keys
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_pi]
    simp only [Fintype.card_fun,Fintype.card_fin,prod_pow_eq_pow_sum]
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos i.2)
  unfold Letters
  rw [Fintype.card_sigma,mul_pow]
  refine (sum_le_sum (s:=univ) fun i _ => step i).trans ?_
  rw [sum_const,smul_eq_mul,card_univ]
  exact Nat.mul_le_mul_right _ hi

end Round

namespace Seven
open Round Binary
abbrev shortBits := 248972640
abbrev rankBits := 342342630
abbrev longBits := 341765991
variable {p m J k b : ℕ} [Fact p.Prime]

theorem two_chunks (hj : 155887202 ≤ J) (hs : Slack J k) :
    (Fintype.card (Chunk J k))^2 ≤ volume 1 k := by
  have hpos : 0 < J := by omega
  have hv : Fintype.card (Chunk J k)^J ≤ volume (shiftBits+1) k := by
    have he : Fintype.card (Chunk J k)^J = Fintype.card (Space J k) := by simp [Space,Grid]
    exact he.trans_le (space_range hpos hs.large).2
  apply (Nat.pow_le_pow_iff_left hpos.ne').mp
  rw [←pow_mul _ 2,Nat.mul_comm 2 J,pow_mul _ J]
  refine (Nat.pow_le_pow_left hv 2).trans ?_
  rw [volume,volume,←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = (2*(shiftBits+1))*k := by ring
    _ ≤ J*k := Nat.mul_le_mul_right _ hj
    _ = _ := by ring

theorem letter_bound {o v : ℕ} (hk : J ≤ k)
    (ho : o ≤ volume (wordBits-shiftBits+2) k)
    (hb : v^b ≤ volume (betaBits+1) k) (h2 : v^2 ≤ volume 1 k) :
    ((J+1)*(o*v^(b+2)))^J ≤ volume longBits (k*J) := by
  have hx : J+1 ≤ volume 1 k := by
    rw [volume,one_mul]
    exact hk.trans_lt Nat.lt_two_pow_self
  rw [←volume_pow]
  apply Nat.pow_le_pow_left
  rw [pow_add]
  refine (Nat.mul_le_mul hx (Nat.mul_le_mul ho (Nat.mul_le_mul hb h2))).trans ?_
  rw [volume_mul,volume_mul,volume_mul]
  exact volume_mono _ (by decide)

namespace Certificate
variable (B : Certificate p m J b)

abbrev Origin := B.L.Orbits
abbrev Outputs := Round.Letters B.Origin (Chunk J (length p m)) J b
abbrev Inputs (p m J : ℕ) := Fin J → Ax (H p m) (E p m) (U p m)

instance originFinite : Fintype B.Origin := by
  let _ := B.L.action
  exact Fintype.ofFinite (Orbit.Classes (Space J (length p m))
    (Layout.Word (Tags p m) (Bits (length p m))))

theorem capacity (hj : 155887202 ≤ J) :
    Fintype.card B.Outputs ≤ volume longBits (length p m*J) := by
  refine (card_letters B.Origin _ J b).trans (letter_bound ?_ ?_ ?_ ?_)
  · have := B.slack.large;omega
  · rw [←Nat.card_eq_fintype_card]
    exact B.orbit
  · exact chunks_fit B.posJ B.slack.large B.ratio
  · exact two_chunks hj B.slack

theorem input_bound :
    Fintype.card (Inputs p m J) ≤ volume shortBits (length p m*J) := by
  rw [Fintype.card_fun,Fintype.card_fin,←volume_pow]
  apply Nat.pow_le_pow_left
  simp only [Ax,Site,H,E,U,Dg,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_add]
  have le : p ≤ 2^digits p := Nat.le_pow_clog (by decide) p
  refine (Nat.pow_le_pow_left le _).trans_eq ?_
  rw [←pow_mul,volume,length]
  congr 1
  unfold shortBits highBits siteBits colorBits
  ring

end Certificate
end Seven
end BOne
