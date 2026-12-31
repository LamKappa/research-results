import RP.SF167.WireCharge
namespace R67.Parcel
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

variable {W₁ W₂ W₃ : Finset (V × V)} {z₀ : V × V} {h₀ : Ruler g q}

variable {p₀ : V → V → ℚ} {S₀ : Finset I}
   {l₀ : Level S₀ tax h} {cap : ℕ}


def tipset (g : Net V E D) (a : I → Pouch D) (T : Finset I) :=
  ((T ×ˢ (univ : Finset Width)).image fun z => (g.ask (a z.1 z.2)).1) ∪
  ((T ×ˢ (univ : Finset Width)).image fun z => (g.ask (a z.1 z.2)).2)

def discount (u tax : I → ℚ) (T : Finset I) := ∑ i ∈ T,(tax i-u i)

omit [Fintype V] [DecidableEq E] [DecidableEq I] [Fintype E] in
theorem tipset_eq (g : Net V E D) (a : I → Pouch D) (T : Finset I) :
    witnessed g a T (tipset g a T) :=
  fun i hi j => ⟨mem_union_left _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,mem_univ j⟩,rfl⟩),
    mem_union_right _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,mem_univ j⟩,rfl⟩)⟩

omit [Fintype V] [DecidableEq E] [DecidableEq I] [Fintype E] in
theorem tipset_size (g : Net V E D) (a : I → Pouch D) (T : Finset I) :
    (tipset g a T).card ≤ 2*(T.card*Sweep.width) := by
  unfold tipset
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq ?_)
  rw [card_product,card_univ,width_size,two_mul]

/-- A connected family of actual endpoint tasks used as one direct unit.
Any internal connected material staying in the same lower board may fund its arms. -/
structure Bundle (g : Net V E D) (a : I → Pouch D) (S : Finset I) (q : V → V → ℚ)
    (b : ℚ) (cap : ℕ) (x y : V) (A : Finset I) (c : ℚ) : Prop where
  sub : A ⊆ S
  take : A.Nonempty
  bound : A.card ≤ cap
  ends : room g a b x y A
  tree : ∃ W,Supplied g univ W ∧ (∀ z ∈ insert y (tipset g a A),g.jobGraph.walk W x z)
     ∧ expense q W ≤ c

omit [Fintype V] [DecidableEq I] in
theorem Bundle.flip (hc : Bundle g a S q b cap x y A c) :
    Bundle g a S q b cap y x A c := by
  obtain ⟨W,hW,hs,he⟩ := hc.tree
  have hy := g.jobGraph.walk_symm (hs _ (mem_insert_self _ _))
  refine ⟨hc.sub,hc.take,hc.bound,⟨fun _ hi => (hc.ends.2 _ hi).symm,
    fun _ hi => (hc.ends.1 _ hi).symm⟩,W,hW,?_,he⟩
  intro z hz
  rcases mem_insert.mp hz with rfl|h
  · exact hy
  exact g.jobGraph.walk_trans hy (hs _ (mem_insert_of_mem h))

theorem Bundle.offer (hc : Bundle g a S q b cap x y A c)
    (hq : Ruler g q) (ha : ∀ v w,g.walk univ v w → jointPrice g p₀ h v w ≤ q v w)
    (hn : 4*(cap*Sweep.width)+1 ≤ n) :
    ∃ z ≤ c,(x,y,A,z) ∈ pieces g a S p₀ h b cap n := by
  obtain ⟨W,hw,hs,he⟩ := hc.tree
  have wire := hq.connected hw ha hs
  have hlen := card_insert_le y (tipset g a A)
  have := tipset_size g a A
  have := Nat.mul_le_mul_right Sweep.width hc.bound
  exact offer_of_wire hc.sub hc.bound (tipset_eq g a A) hc.ends
    (wire.relax (Subset.refl _) (by omega) he)

def machine (g : Net V E D) (a : I → Pouch D) (S : Finset I) (p₀ : V → V → ℚ)
    (h b : ℚ) (cap n : ℕ) (u tax : I → ℚ) :=
  device (pieces g a S p₀ h b cap n) u tax

def green (g : Net V E D) (a : I → Pouch D) (S : Finset I) (p₀ : V → V → ℚ)
    (h b : ℚ) (cap n : ℕ) (u : I → ℚ) :=
    ∀ j ∈ pieces g a S p₀ h b cap n, (∑ i ∈ j.2.2.1,u i) ≤ j.2.2.2

theorem Bundle.lane (hc : Bundle g a S q b cap x y A c)
    (hq : Ruler g q) (ha : ∀ v w,g.walk univ v w → jointPrice g p₀ h v w ≤ q v w)
    (hn : 4*(cap*Sweep.width)+1 ≤ n)
    (hgreen : green g a S p₀ h b cap n u) (htax : ∀ i ∈ S,0 ≤ tax i) :
    ∃ d ≤ c+discount u tax A,Lane g a (machine g a S p₀ h b cap n u tax) b x y A d := by
  obtain ⟨d,hd,hd'⟩ := hc.offer hq ha hn
  obtain ⟨e,he,he'⟩ := hc.flip.offer hq ha hn
  let f t := t-(∑ i ∈ A,u i)+∑ i ∈ A,tax i
  let M := pieces g a S p₀ h b cap n
  let i : ↥M := ⟨(x,y,A,d),hd'⟩
  let j : ↥M := ⟨(y,x,A,e),he'⟩
  have ha' : (∑ i ∈ A,u i) ≤ d := hgreen _ hd'
  have ht : 0 ≤ ∑ i ∈ A,tax i := sum_nonneg fun _ hi => htax _ (hc.sub hi)
  have hp : 0 ≤ f d := add_nonneg (sub_nonneg.mpr ha') ht
  refine ⟨max (f d) (f e),?_,hc.take,hc.ends,hp.trans (le_max_left ..),?_,
    ⟨i,rfl,rfl,rfl,le_max_left ..⟩,⟨j,rfl,rfl,rfl,le_max_right ..⟩⟩
  · unfold discount f
    rw [sum_sub_distrib]
    apply max_le <;> linarith only [hd,he]
  · rcases le_total (f e) (f d) with h|h
    · exact ⟨i,(max_eq_left h).symm⟩
    exact ⟨j,(max_eq_right h).symm⟩

end
end R67.Parcel
