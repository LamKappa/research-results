import RP.SF85.PortLadder
namespace R85.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}

variable {P : Prefix g a H} {J : Finset (V × V)} {q f : V × V → ℚ}


def Prefix.introduce (P : Prefix g a H) (x : V) : Prefix g a (insert x H) :=
  ⟨P.material,P.claims,P.serve,fun i hi => by
    obtain ⟨v,hv,hw⟩ := P.hold i hi
    exact ⟨v,mem_insert_of_mem hv,hw⟩⟩

omit [DecidableEq I] in
theorem Prefix.one_more (P : Prefix g a H) (x : V) :
    (groups (P.introduce x):ℚ) ≤ (groups P:ℚ)+1 := by
  have h1 : groups (P.introduce x) ≤ groups P+1 := by
    simp only [groups,Net.spread,introduce,image_insert]
    exact card_insert_le _ _
  exact_mod_cast h1

/-- q already includes two charges at rate f. The chosen rates are local
to each ordered pair. -/
structure Tariff [Fintype E] (g : Net V E D) (a : I → Pouch D) (u : I → ℚ) (L : Finset I)
    (q f : V × V → ℚ) : Prop where
  fee : ∀ e, 0 ≤ f e
  price : ∀ e, 0 ≤ q e
  full : ∀ e, g.walk univ e.1 e.2 → ∀ H,
    Deliver g a H u L e.1 e.2 (q e-2*f e) (f e)

namespace Tariff
variable [Fintype E]
variable (d : Tariff g a u L q f)
include d

theorem push (P : Prefix g a H) {e : V × V} (h : g.walk univ e.1 e.2) :
    ∃ R : Prefix g a (insert e.1 H), Advance (P.introduce e.1) R L e.1 e.2 ∧
      debit u R + f e*(groups R:ℚ) ≤ debit u P + q e + f e*(groups P:ℚ) := by
  obtain ⟨R,hr,he⟩ := d.full e h _ (P.introduce e.1)
    ⟨_,mem_insert_self _ _,g.walk_self _ _⟩
  have h1 := mul_le_mul_of_nonneg_left (P.one_more e.1) (d.fee e)
  unfold charge joinsPaid at he
  have h2 : debit u (P.introduce e.1) = debit u P := rfl
  refine ⟨R,hr,?_⟩
  linarith only [he,h1,h2]

theorem execute (hj : Supplied g univ J)
    (hh : 0 ≤ h) (hb : ∀ e ∈ J, f e ≤ h) (P : Prefix g a H) (hp : P.claims ⊆ L) :
    ∃ H' : Finset V, ∃ R : Prefix g a H',
      P.material ⊆ R.material ∧ P.claims ⊆ R.claims ∧ R.claims ⊆ L ∧
      Supplied g R.material J ∧ debit u R ≤ debit u P + (∑ e ∈ J, q e) + h*(groups P:ℚ) := by
  induction J using Finset.strongInductionOn generalizing h H with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with h0|hn
    · refine ⟨H,P,Subset.refl _,Subset.refl _,hp,?_,?_⟩
      · simp [Supplied,h0]
      · rw [h0,sum_empty,add_zero]
        exact le_add_of_nonneg_right (mul_nonneg hh (Nat.cast_nonneg _))
    obtain ⟨e,he,hm⟩ := exists_max_image J f hn
    obtain ⟨R,ha,hb'⟩ := d.push P (hj e he)
    obtain ⟨A,S,hs,hs',hS,h1,h2⟩ :=
      ih (J.erase e) (erase_ssubset he) (fun v hv => hj v (mem_erase.mp hv).2)
        (d.fee _) (fun v hv => hm _ (mem_erase.mp hv).2) R
        (ha.only.trans (union_subset hp (Subset.refl _)))
    refine ⟨A,S,Subset.trans ha.sub hs,Subset.trans ha.keep hs',hS,?_,?_⟩
    · intro v hv
      by_cases hn : v=e
      · subst v;exact g.lift_walk ha.path hs
      exact h1 _ (mem_erase.mpr ⟨hn,hv⟩)
    rw [← add_sum_erase _ _ he]
    linarith only [hb',h2,mul_le_mul_of_nonneg_right (hb e he)
      (Nat.cast_nonneg (α:=ℚ) (groups P))]

end Tariff

end
end R85.Parcel

