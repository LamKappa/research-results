import RP.SF167.MultiPost
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}
variable {X Y W : Finset V}

variable {J₀ : Finset (V × V)}

def Supplied (g : Net V E D) (P : Finset E) (J₀ : Finset (V × V)) :=
  ∀ z ∈ J₀, g.walk P z.1 z.2

def Fleet (g : Net V E D) (a : I → Pouch D) (H : Finset V) (u : I → ℚ)
    (L : Finset I) (k : ℚ) (X : Finset V) (J₀ : Finset (V × V))
    (n : ℕ) (c : ℚ) : Prop :=
  ∃ P : Prefix g a H, P.claims ⊆ L ∧ (∀ x ∈ X, Pinned g H P.material x) ∧
    Supplied g P.material J₀ ∧ debit u P ≤ c + k*((n:ℚ)+H.card-(groups P:ℚ))

omit [DecidableEq I] in
theorem Fleet.start (g : Net V E D) (a : I → Pouch D) (H : Finset V) (u : I → ℚ)
    (L : Finset I) (hk : 0 ≤ k) : Fleet g a H u L k H ∅ 0 0 := by
  refine ⟨beginAt g a H,empty_subset _,fun _ hx => starts _ _ hx,by simp [Supplied],?_⟩
  have hc : groups (beginAt g a H) ≤ H.card := card_image_le
  have hd : (groups (beginAt g a H):ℚ) ≤ H.card := by exact_mod_cast hc
  rw [Nat.cast_zero,zero_add,zero_add]
  have he : debit u (beginAt g a H) = 0 := by simp [debit,beginAt]
  exact he.trans_le (mul_nonneg hk (sub_nonneg.mpr hd))

theorem Fleet.add (hf : Fleet g a H u L k X J₀ n c) (hx : x ∈ X)
    (h : Deliver g a H u L x y s k) :
    Fleet g a H u L k (insert y X) (insert (x,y) J₀) (n+1) (c+s) := by
  obtain ⟨P,hp,he,hj,ht⟩ := hf
  obtain ⟨Q,hq,hc⟩ := h P (he _ hx)
  refine ⟨Q,hq.only.trans (union_subset hp (Subset.refl _)),?_,?_,?_⟩
  · intro v hv
    rcases mem_insert.mp hv with h1|h1
    · rw [h1]; exact hq.pin (he _ hx)
    · exact (he _ h1).push (g.walk_self _ _) hq.sub
  · intro v hv
    rcases mem_insert.mp hv with h1|h1
    · rw [h1]; exact hq.path
    · exact g.lift_walk (hj _ h1) hq.sub
  · rw [Nat.cast_add,Nat.cast_one]
    unfold charge joinsPaid at hc
    linarith only [ht,hc]

omit [DecidableEq I] in
theorem Fleet.finish (hf : Fleet g a H u L k X J₀ n c) (hk : 0 ≤ k) :
    ∃ F S, S ⊆ L ∧ Supplied g F J₀ ∧ (∀ i ∈ S, Known g a F i) ∧
      p*g.bill F - ∑ i ∈ S, u i ≤ c + k*((n:ℚ)+H.card) := by
  obtain ⟨P,hp,_,hj,ht⟩ := hf
  exact ⟨P.material,P.claims,hp,hj,P.serve,ht.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_self _ (Nat.cast_nonneg _)) hk))⟩

structure Root (g : Net V E D) (a : I → Pouch D) (u : I → ℚ) (L : Finset I)
    (fixed : Finset D) (h final : ℚ) where
  anchors : Finset V
  pins : Finset V
  tasks : Finset (V × V)
  count : ℕ
  price : ℚ
  build : Fleet g a anchors u L h pins tasks count price
  force : ∀ F, Supplied g F tasks → ∀ d ∈ fixed, g.walk F (g.ask d).1 (g.ask d).2
  addFee : final = price + h*((count:ℚ)+anchors.card)

variable {fixed : Finset D}

omit [DecidableEq I] in
theorem Root.read (r : Root g a u L fixed h c) (hh : 0 ≤ h) :
    ∃ F S, S ⊆ L ∧ (∀ d ∈ fixed, g.walk F (g.ask d).1 (g.ask d).2) ∧
      (∀ i ∈ S, Known g a F i) ∧ p*g.bill F - ∑ i ∈ S, u i ≤ c := by
  obtain ⟨F,S,hs,hw,he,hc⟩ := r.build.finish hh
  exact ⟨F,S,hs,r.force F hw,he,hc.trans_eq r.addFee.symm⟩

end
end R67.Parcel
