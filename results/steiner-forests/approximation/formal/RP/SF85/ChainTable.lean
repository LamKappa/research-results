import RP.SF85.CleanMetric
namespace R85.Parcel
noncomputable section
open Finset
open scoped Classical
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band


structure Speaks (g : Net V E D) (dev : Device V I J) (S : Finset I)
    (q : V → V → ℚ) : Prop where
  mentioned : ∀ j,(dev.info j).keys ⊆ S
  blank : ∀ x y,g.walk univ x y → Install dev x y ∅ (q x y)

def Drawn (dev : Device V I J) (x y : V) (A : Finset I) (c : ℚ) (n : ℕ) :=
  ∃ l, Path dev x y l ∧ allKeys (l.map dev.info)=A ∧
    (l.map dev.info).Pairwise (fun a b => Disjoint a.keys b.keys) ∧
    l.length ≤ n ∧ dev.fee l ≤ c

omit [Fintype V] [DecidableEq V] in
theorem Install.head (hc : Install dev x y A c) (ht : Drawn dev y z T d n)
    (hd : Disjoint A T) : Drawn dev x z (A ∪ T) (c+d) (n+1) := by
  obtain ⟨j,hx,hy,hk,hp⟩ := hc.place
  obtain ⟨l,hl,he,hs,h₁,h₂⟩ := ht
  refine ⟨j::l,.leg hx (hy.symm ▸ hl),?_,?_,Nat.succ_le_succ h₁,?_⟩
  · rw [List.map_cons,allKeys,hk,he]
  · rw [List.map_cons,List.pairwise_cons,hk]
    exact ⟨key_absent (he.symm ▸ hd),hs⟩
  rw [Device.fee,List.map_cons,price_cons]
  exact add_le_add hp h₂

omit [Fintype V] [DecidableEq V] in
theorem Install.one (hc : Install dev x y A c) : Drawn dev x y A c 1 := by
  have ht : Drawn dev y y ∅ 0 0 := ⟨[],.stay _,rfl,by simp,le_rfl,le_rfl⟩
  simpa only [union_empty,add_zero] using hc.head ht (disjoint_empty_right _)

omit [Fintype V] [DecidableEq V] in
theorem ChainBid.write (l : ChainBid g a dev q b x y A c) (hs : Speaks g dev S q) :
    A ⊆ S ∧ Drawn dev x y A c (2*A.card+1) := by
  induction l with
  | direct hw =>
    refine ⟨empty_subset _,?_⟩
    simpa using (hs.blank _ _ hw).one
  | @cons x y z w K T c t hw hl hd _ ih =>
    obtain ⟨j,_,_,he,_⟩ := hl.forward.place
    have hk := he ▸ hs.mentioned j
    have hx := (hs.blank _ _ hw).head (hl.forward.head ih.2 hd) (disjoint_empty_left _)
    rw [empty_union,←add_assoc] at hx
    obtain ⟨l,h₁,h₂,h₃,h₄,h₅⟩ := hx
    refine ⟨union_subset hk ih.1,l,h₁,h₂,h₃,?_,h₅⟩
    rw [card_union_of_disjoint hd]
    have := card_pos.mpr hl.nonempty
    omega

variable [Fintype J]
theorem Speaks.bound (s : Speaks g dev S q) (a : I → Pouch D) (m : ℕ)
    (hq : Ruler g q) (b : ℚ) (hh : g.walk univ x y) :
    dev.table m (2*S.card+1) x y ≤ lowestCost a dev b hq x y := by
  obtain ⟨_,h⟩ := (cost_low a dev b hq hh).1
  obtain ⟨hs,l,h₁,_,h₂,h₃,h₄⟩ := h.write s
  have := card_le_card hs
  exact (table_le m h₁ h₂ (by omega)).trans h₄

theorem Speaks.mapped (s : Speaks g dev S q) (a : I → Pouch D) (m : ℕ)
    (hq : Ruler g q) (b : ℚ) (hh : g.walk univ x y) :
    jointPrice g (dev.table m (2*S.card+1)) (4*b) x y ≤ extendedPrice a dev b hq x y := by
  rw [jointPrice,extendedPrice,groundPrice,ite_eq_left hh]
  exact min_le_min le_rfl (add_le_add (s.bound a m hq b hh) le_rfl)

end
end R85.Parcel

