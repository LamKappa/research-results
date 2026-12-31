import RP.SF167.MultiCord
/-! A non-amortized formulation with a single payable obstruction.
The obstruction is regenerated only by a merger of anchored components. -/
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}


def Earn (P : Prefix g a H) (u : I → ℚ) (x y : V) (L S : Finset I) (b c : ℚ) :=
  ∃ Q, Advance P Q (L ∪ S) x y ∧
    charge u P Q ≤ c + bonus P x S b + 4*b*joinsPaid P Q

theorem repair_seen (hc : Cord g a H L u h b x y S c n)
    (hh : ∀ {x' y' T t m}, m < n → Cord g a H L u h b x' y' T t m →
      ∀ Q : Prefix g a H, Pinned g H Q.material x' → Earn Q u x' y' L T b t)
    (hb : 0 ≤ b) (hx : Pinned g H P.material x) (he : Visible P x S) :
    Earn P u x y L S b c := by
  obtain ⟨z,T,t,m,hT,ht,hm,htail,hno,v,hw,hpath⟩ := hc.last he
  obtain ⟨Q,hq,hprice⟩ := hpath.use P u hw
  obtain ⟨R,hr,hpaid⟩ := hh hm htail Q (hq.pin hx)
  have h₁ := hq.seen_after hx (disjoint_empty_left _) hno hb
  have h₂ := mul_nonneg hb hq.pay_nn
  refine ⟨R,(hq.allow (empty_subset _)).next
    (hr.allow (union_subset_union (Subset.refl _) hT)),?_⟩
  rw [← charge_add u P Q R,← joins_add P Q R,bonus,ite_eq_left he]
  linarith only [ht,hprice,hpaid,h₁,h₂]

theorem decode (hb : 0 ≤ b) (hprev : h ≤ 2*b)
    (hc : Cord g a H L u h b x y S c n)
    (P : Prefix g a H) (hx : Pinned g H P.material x) :
    Earn P u x y L S b c := by
  induction n using Nat.strong_induction_on generalizing P S c x y with
  | h n ih =>
    have earlier : ∀ {x' y' T t m}, m < n → Cord g a H L u h b x' y' T t m →
        ∀ Q : Prefix g a H, Pinned g H Q.material x' → Earn Q u x' y' L T b t :=
      fun {_ _ _ _ m} hm h' Q hq => ih m hm h' Q hq
    have ready (Q : Prefix g a H) (hq : Pinned g H Q.material x) (hv : Visible Q x S) :=
      repair_seen hc earlier hb hq hv
    by_cases he : Visible P x S
    · exact ready P hx he
    cases hc with
    | empty =>
      exact ⟨P,.nil _ _ _,by simp [charge,joinsPaid,bonus,Visible]⟩
    | @cons x v y S T c t m first tail sep =>
      by_cases hs : Disjoint S P.claims
      · obtain ⟨Q,hq,hprice⟩ := first.pay P hx hs
        obtain ⟨R,hr,hpaid⟩ := earlier (Nat.lt_succ_self _) tail Q (hq.pin hx)
        have h0 : ¬Visible P x T := fun he' => he (he'.sub subset_union_right)
        have hd : Disjoint (L ∪ S) T := disjoint_union_left.mpr ⟨tail.disjoint,sep⟩
        have h1 := hq.seen_after hx hd h0 hb
        have h2 := mul_nonneg hb hq.pay_nn
        have hp := mul_le_mul_of_nonneg_right hprev hq.pay_nn
        refine ⟨R,(hq.allow (union_subset_union (Subset.refl _) subset_union_left)).next
          (hr.allow (union_subset_union (Subset.refl _) subset_union_right)),?_⟩
        rw [← charge_add u P Q R,← joins_add P Q R,bonus,ite_eq_right he]
        linarith only [hprice,hpaid,h1,h2,hp]
      · obtain ⟨i,hi,hm⟩ := not_disjoint_iff.mp hs
        have hi' : i ∈ S ∪ T := mem_union_left _ hi
        obtain ⟨Q,hq,hprice,hv⟩ := advance_visible i hi' hm (first.left i hi) u
        obtain ⟨R,hr,hpaid⟩ := ready Q (hq.pin hx) hv
        have h1 := hq.seen_after hx (disjoint_empty_left _) he hb
        rw [bonus,ite_eq_left hv] at h1 hpaid
        refine ⟨R,(hq.allow (empty_subset _)).next hr,?_⟩
        rw [← charge_add u P Q R,← joins_add P Q R,bonus,ite_eq_right he]
        linarith only [h1,hprice,hpaid,hb]

def Deliver (g : Net V E D) (a : I → Pouch D) (H : Finset V) (u : I → ℚ)
    (S : Finset I) (x y : V) (c k : ℚ) :=
  ∀ P : Prefix g a H, Pinned g H P.material x → ∃ Q, Advance P Q S x y ∧
    charge u P Q ≤ c + k*(1 + joinsPaid P Q)

theorem Cord.account (hb : 0 ≤ b) (hprev : h ≤ 2*b)
    (hc : Cord g a H L u h b x y S c n) : Deliver g a H u (L ∪ S) x y c (4*b) := by
  intro P hx
  obtain ⟨Q,hq,hp⟩ := decode hb hprev hc P hx
  have hh : bonus P x S b ≤ b := by unfold bonus; split <;> first | exact hb | exact le_rfl
  exact ⟨Q,hq,by linarith only [hp,hh,hb]⟩

end
end R67.Parcel
