import RP.SF165.Supply.Progress

/-! Bounded task plans. The receipt records only ID sets, not a second
priceable identity for a replacement. A direct action pays exactly the
shortfall between its standard and chosen prize. -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Spec Device picks in_picks picks_bound device)
open R67.Net.Band
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u u' : I → ℚ} {k h c s t b : ℚ}
    {P Q R : Prefix g a H} {r m n : ℕ} {q : V → V → ℚ} {f : I → Pouch D}

def room (g : Net V E D) (a : I → Menu D) (b : ℚ) (x y : V) (T : Finset I) :=
  (∀ i ∈ T, ∀ m ∈ (a i).choices, Link g x (entry g a i m) b) ∧
  (∀ i ∈ T, ∀ m ∈ (a i).choices, Link g (entry g a i m) y b)

/-- A comparison may choose a different legal option at each ID. Its
chosen packet needs only half of the actual monetary test radius. -/
def central (g : Net V E D) (f : I → Pouch D) (b : ℚ) (x y : V) (T : Finset I) :=
  (∀ i ∈ T, Link g x (g.ask (f i center)).1 (Cfg.phys*b)) ∧
  ∀ i ∈ T, Link g (g.ask (f i center)).1 y (Cfg.phys*b)

def Models (g : Net V E D) (a : I → Menu D) (u : I → ℚ)
    (f : I → Pouch D) (u' : I → ℚ) (S : Finset I) (b : ℚ) : Prop :=
  ∀ i ∈ S, ∃ m ∈ (a i).choices, f i=(a i).packet m ∧ u' i=u i-(a i).fee m ∧
    ∀ w ∈ (a i).choices, g.within (entry g a i m) (entry g a i w) b

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Models.roomy (hs : Models g a u f u' S b) (ht : T ⊆ S)
    (hc : central g f b x y T) : room g a b x y T := by
  have he : Cfg.phys*b+Cfg.phys*b=b := by rw [←two_mul,←mul_assoc,phys_half,one_mul]
  constructor
  · intro i hi z hz
    obtain ⟨m,_,hm,_,hd⟩ := hs _ (ht hi)
    have hw := hc.1 i hi
    rw [hm] at hw
    exact (hw.compose (valued (hd z hz))).weaken he.le
  intro i hi z hz
  obtain ⟨m,_,hm,_,hd⟩ := hs _ (ht hi)
  have hw := hc.2 i hi
  rw [hm] at hw
  exact ((valued (hd z hz)).symm.compose hw).weaken he.le

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Models.selected (hs : Models g a u f u' S b) (ht : T ⊆ S)
    (hw : ∀ i ∈ T,covers g X (f i)) :
    witnessed g a T X ∧ adjustment g a T X ≤ (∑ i ∈ T,u i) - ∑ i ∈ T,u' i := by
  constructor
  · intro i hi
    obtain ⟨m,hm,hq,_,_⟩ := hs _ (ht hi)
    exact (a i).filled (p:=covers g X) hm (hq ▸ hw i hi)
  unfold adjustment
  rw [←sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨m,_,hq,he,_⟩ := hs _ (ht hi)
  rw [he,sub_sub_cancel]
  exact (a i).minimum (p:=covers g X) (m:=m) (hq ▸ hw i hi)

variable [Fintype E]

def admissible (g : Net V E D) (a : I → Menu D) (b : ℚ) (x y : V)
    (S : Finset I) (X : Finset V) :=
  y ∈ X ∧ witnessed g a S X ∧
    (∀ i ∈ S,∀ m ∈ (a i).choices, direct g x (entry g a i m) ≤ b ∧
      g.walk univ x (entry g a i m)) ∧
    ∀ i ∈ S,∀ m ∈ (a i).choices, direct g (entry g a i m) y ≤ b ∧
      g.walk univ (entry g a i m) y

def pieces (g : Net V E D) (a : I → Menu D) (S : Finset I) (q : V → V → ℚ)
    (h b : ℚ) (w n : ℕ) : Finset (Spec V I) :=
  ((univ : Finset V) ×ˢ univ ×ˢ picks S w).biUnion fun R =>
    ((plans g univ (jointPrice g q h) n {R.1}).filter fun l =>
      admissible g a b R.1 R.2.1 R.2.2 l.1).image
        (fun l => (R.1,R.2.1,R.2.2,l.2 + adjustment g a R.2.2 l.1))

theorem in_pieces :
    (x,y,T,c) ∈ pieces g a S q h b r n ↔
    T ⊆ S ∧ T.card ≤ r ∧ ∃ X w, (X,w) ∈ plans g univ (jointPrice g q h) n {x} ∧
      admissible g a b x y T X ∧ c=w+adjustment g a T X := by
  constructor
  · intro ht
    obtain ⟨⟨v,w,B⟩,he,hp⟩ := mem_biUnion.mp ht
    obtain ⟨⟨X,s⟩,hX,hc⟩ := mem_image.mp hp
    change (v,w,B,s+adjustment g a B X) = (x,y,T,c) at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hc
    obtain ⟨h1,h2⟩ := in_picks.mp (mem_product.mp (mem_product.mp he).2).2
    exact ⟨h1,h2,X,s,(mem_filter.mp hX).1,(mem_filter.mp hX).2,rfl⟩
  · rintro ⟨hs,hc,X,z,h1,h2,rfl⟩
    exact mem_biUnion.mpr ⟨(x,y,T),mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_univ _,in_picks.mpr ⟨hs,hc⟩⟩⟩,mem_image.mpr ⟨(X,z),mem_filter.mpr ⟨h1,h2⟩,rfl⟩⟩

theorem Admits (ht : T ⊆ S) (ht' : T.card ≤ r)
    (h1 : witnessed g a T X) (h2 : room g a b x y T)
    (hw : (X,c) ∈ plans g univ (jointPrice g q h) n {x}) (hy : y ∈ X) :
    (x,y,T,c+adjustment g a T X) ∈ pieces g a S q h b r n := by
  refine in_pieces.mpr ⟨ht,ht',X,c,hw,⟨hy,h1,?_,?_⟩,rfl⟩
  · exact fun _ hi _ hm => ⟨direct_le (h2.1 _ hi _ hm),(h2.1 _ hi _ hm).reachable⟩
  exact fun _ hi _ hm => ⟨direct_le (h2.2 _ hi _ hm),(h2.2 _ hi _ hm).reachable⟩

theorem offer_of_wire (hs : Models g a u f u' S b)
    (ht : T ⊆ S) (ht' : T.card ≤ r)
    (h1 : ∀ i ∈ T,covers g X (f i)) (h2 : central g f b x y T)
    (hw : Wire g univ (jointPrice g q h) x (insert y X) n c) :
    ∃ z ≤ c + ((∑ i ∈ T,u i) - ∑ i ∈ T,u' i), (x,y,T,z) ∈ pieces g a S q h b r n := by
  obtain ⟨R,hR,k,hk,z,hz,he⟩ := hw
  have hr : ∀ i ∈ T,covers g R (f i) := fun i hi j =>
    ⟨hR (mem_insert_of_mem (h1 _ hi j).1),hR (mem_insert_of_mem (h1 _ hi j).2)⟩
  obtain ⟨hw',hq⟩ := hs.selected ht hr
  exact ⟨_,add_le_add hz hq,Admits ht ht' hw' (hs.roomy ht h2)
    (plans_spec.mpr ⟨k,hk,he⟩) (hR (mem_insert_self _ _))⟩

theorem ordinary_in (r : ℕ) (hn : 1 ≤ n) (hw : g.walk univ x y) :
    ∃ z ≤ jointPrice g q h x y, (x,y,∅,z) ∈ pieces g a S q h b r n := by
  have hc : Wire g univ (jointPrice g q h) x (insert y ∅) n (jointPrice g q h x y) :=
    (Wire.single hw).relax (Subset.refl _) hn le_rfl
  obtain ⟨R,hR,k,hk,z,hz,he⟩ := hc
  refine ⟨_,?_,Admits (a:=a) (b:=b) (empty_subset S)
    (show (∅ : Finset I).card ≤ r by simp) (by simp [witnessed]) (by simp [room])
    (plans_spec.mpr ⟨k,hk,he⟩) (hR (mem_insert_self _ _))⟩
  simpa only [adjustment,sum_empty,add_zero] using hz

end
end R65.Supply.Sale
