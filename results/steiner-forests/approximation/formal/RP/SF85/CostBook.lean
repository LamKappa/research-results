import RP.SF85.CostItem
namespace R85.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


def Works (g : Net V E D) (a : I → Pouch D) (L : Finset I) (u : I → ℚ) (h : ℚ)
    (d : Device V I Γ) (κ n : ℕ) (step : Γ → Action g a) :=
  ∀ j H (P : Prefix g a H), Pinned g H P.material (d.src j) →
    Disjoint (d.info j).keys P.claims →
    let e := step j H P
    Advance P e.out (L ∪ (d.info j).keys) (d.src j) (d.dst j) ∧
      charge u P e.out ≤ (d.info j).price + h*joinsPaid P e.out ∧
      Bound P e (L ∪ (d.info j).keys) κ n

def assigned {R : Finset (Spec V I)} (q : V → V → ℚ) (h b : ℚ) (n : ℕ)
    (rt : Router g a) (j : ↥R) : Action g a :=
  fulfill q h b n rt j.val.1 j.val.2.1 j.val.2.2.1 j.val.2.2.2

theorem works_ok {rt : Router g a} (hd : Delivers g a L u h q κ rt)
    (hs : Disjoint L S) (ht : ∀ i ∈ S, 0 ≤ tax i) (b : ℚ) (r n : ℕ) :
    Works g a L u h (device (pieces g a S q h b r n) u tax) κ n
      (assigned q h b n rt) := by
  rintro ⟨⟨x,y,B,c⟩,hj⟩ H P hx hB
  have h1 : B ⊆ S := (in_pieces.mp hj).1
  obtain ⟨ha,_,hb,hc⟩ := fulfill_ok hd hj (hs.mono_right h1) hx hB
  have h2 : 0 ≤ ∑ i ∈ B, tax i := sum_nonneg fun _ hi => ht _ (h1 hi)
  exact ⟨ha,hb.trans (add_le_add (le_add_of_nonneg_right h2) le_rfl),hc⟩

def via (P : Prefix g a H) (x v z : V) := pay (pay P x v) v z

omit [QCode V] in
theorem paid_link (hl : Link g v y b) (hw : g.walk P.material x v)
    (u : I → ℚ) :
    Advance P (via P x v y) ∅ x y ∧ charge u P (via P x v y) ≤ b := by
  have h1 : g.walk (P.material ∪ ∅) x v := g.lift_walk hw subset_union_left
  obtain ⟨h2,h3⟩ := on_route (P:=P) h1 ∅
  obtain ⟨h4,h5⟩ := link_price hl (pay P x v) ∅
  refine ⟨h2.next h4,?_⟩
  have h6 := (checkout P x v u).trans h3
  have h7 := (checkout (pay P x v) v y u).trans h5
  rw [g.bill_empty,mul_zero] at h6
  rw [via,← charge_add _ _ (pay P x v) _]
  exact (add_le_add h6 h7).trans_eq (zero_add _)

omit [QCode V] in
theorem via_links (hx : Link g x v b) (hy : Link g v y b)
    (P : Prefix g a H) (u : I → ℚ) :
    Advance P (via P x v y) ∅ x y ∧ g.walk (via P x v y).material x v ∧
      charge u P (via P x v y) ≤ b+b := by
  obtain ⟨h2,h3⟩ := link_price hx P ∅
  obtain ⟨h4,h5⟩ := link_price hy (pay P x v) ∅
  refine ⟨h2.next h4,g.lift_walk h2.path h4.sub,?_⟩
  rw [via,← charge_add _ _ (pay P x v) _]
  exact add_le_add ((checkout P x v u).trans h3) ((checkout (pay P x v) v y u).trans h5)
end
end R85.Parcel.Dispatch

