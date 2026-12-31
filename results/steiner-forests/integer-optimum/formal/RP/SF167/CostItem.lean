import RP.SF167.CostPanel
namespace R67.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}
open Net.Band
variable {l : List (V × V)}


def approved (g : Net V E D) (a : I → Pouch D) (q : V → V → ℚ) (h b : ℚ)
    (n : ℕ) (x y : V) (B : Finset I) (c : ℚ) :=
  (Net.Band.Desk.scripts g univ (jointPrice g q h) n {x}).filter fun l =>
    l.1.2=c ∧ admissible g a b x y B l.1

def pointer (g : Net V E D) (a : I → Pouch D) (q : V → V → ℚ) (h b : ℚ)
    (n : ℕ) (x y : V) (B : Finset I) (c : ℚ) :=
  (approved g a q h b n x y B c).serial.head?.getD ((∅,0),[])

theorem witness (hc : (x,y,B,c) ∈ pieces g a S q h b r n) :
    let l := pointer g a q h b n x y B c
    ∃ Y, ((Y,c),l.2) ∈ Net.Band.Desk.scripts g univ (jointPrice g q h) n {x} ∧
      y ∈ Y ∧ witnessed g a B Y := by
  obtain ⟨_,_,X,hX,ha⟩ := in_pieces.mp hc
  obtain ⟨j,hj⟩ := Net.Band.Desk.backptr hX
  have hm : ((X,c),j) ∈ approved g a q h b n x y B c :=
    mem_filter.mpr ⟨hj,rfl,ha⟩
  unfold pointer
  cases he : (approved g a q h b n x y B c).serial.head? with
  | none =>
    have hh := mem_serial.mpr hm
    rw [List.head?_eq_none_iff.mp he] at hh
    contradiction
  | some e =>
    obtain ⟨⟨Y,t⟩,l⟩ := e
    have hh : ((Y,t),l) ∈ approved g a q h b n x y B c :=
      mem_serial.mp (List.mem_of_mem_head? (by simp [he]))
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hh
    change t=c at h2
    subst t
    exact ⟨_,h1,h3.1,h3.2.1⟩

def fulfill (q : V → V → ℚ) (h b : ℚ) (n : ℕ) (rt : Router g a)
    (x y : V) (B : Finset I) (c : ℚ) : Action g a :=
  fun H P =>
    let l := pointer g a q h b n x y B c
    let e := panel (joint q h rt) l.2 H P
    ⟨claim e.out B,e.ticks⟩

theorem fulfill_ok (hd : Delivers g a L u h q κ rt)
    (hc : (x,y,B,c) ∈ pieces g a S q h b r n) (hl : Disjoint L B)
    (hx : Pinned g H P.material x) (hs : Disjoint B P.claims) :
    let e := fulfill q h b n rt x y B c H P
    Advance P e.out (L ∪ B) x y ∧ B ⊆ e.out.claims ∧
      charge u P e.out ≤ c - (∑ i ∈ B, u i) + h*joinsPaid P e.out ∧
      Bound P e (L ∪ B) κ n := by
  let l := pointer g a q h b n x y B c
  let e := panel (joint q h rt) l.2 H P
  let R := claim e.out B
  obtain ⟨Y,hh,hy,hw⟩ := witness hc
  have h0 : ∀ v ∈ ({x} : Finset V), g.walk P.material x v := by
    intro v hv
    rw [mem_singleton.mp hv];exact g.walk_self _ _
  obtain ⟨_,hr,hv,hpay,hb⟩ := panel_ok hd hh hx h0
  have he : Advance P e.out L x x := hr
  have h1 : Disjoint B e.out.claims := disjoint_left.mpr (fun i hi he' =>
    disjoint_left.mp hs hi (he.untouched hl i hi he'))
  obtain ⟨h2,h3⟩ := claim_ok (he.pin hx) hw hv h1 u
  change Advance P R (L ∪ B) x y ∧ B ⊆ R.claims ∧ charge u P R ≤
    c - (∑ i ∈ B, u i) + h*joinsPaid P R ∧ Bound P ⟨R,e.ticks⟩ (L ∪ B) κ n
  change R.claims=e.out.claims ∪ B at h2
  have h4 : Advance e.out R (L ∪ B) x y :=
    ⟨Subset.refl _,by rw [h2];exact subset_union_left,by
      rw [h2];exact union_subset_union (Subset.refl _) subset_union_right,hv _ hy⟩
  refine ⟨(he.allow subset_union_left).next h4,by rw [h2];exact subset_union_right,?_,?_⟩
  · rw [← charge_add _ _ e.out _]
    change charge u P e.out + charge u e.out (claim e.out B) ≤
      c - _ + h*joinsPaid P e.out
    rw [h3]
    linarith only [hpay]
  intro A hA
  have h5 := hb A (subset_union_left.trans hA)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (h4.mono hA)) e.ticks).trans h5
end
end R67.Parcel.Dispatch
