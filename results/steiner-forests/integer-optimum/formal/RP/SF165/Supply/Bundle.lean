import RP.SF165.Supply.Shape
import RP.SF165.Supply.Board

/-! One public table covers every hidden simultaneous choice of modes.
All ID reductions are realized as additional nominal charges at the
corresponding arc, so the promoted table is independent of the view. -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize width_size
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel (Supplied)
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
    ∀ i ∈ T,covers g (tipset g a T) (a i) :=
  fun i hi j => ⟨mem_union_left _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,mem_univ j⟩,rfl⟩),
    mem_union_right _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,mem_univ j⟩,rfl⟩)⟩

omit [Fintype V] [DecidableEq E] [DecidableEq I] [Fintype E] in
theorem tipset_size (g : Net V E D) (a : I → Pouch D) (T : Finset I) :
    (tipset g a T).card ≤ 2*(T.card*Grades.width) := by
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
  ends : central g a b x y A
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


variable {pub : I → Menu D} {pay : I → ℚ}

theorem Bundle.offer (hc : Bundle g a S q b cap x y A c)
    (hm : Models g pub pay a u S b)
    (hq : Ruler g q) (ha : ∀ v w,g.walk univ v w → jointPrice g p₀ h v w ≤ q v w)
    (hn : 4*(cap*Grades.width)+1 ≤ n) :
    ∃ z ≤ c + ((∑ i ∈ A,pay i) - ∑ i ∈ A,u i), (x,y,A,z) ∈ pieces g pub S p₀ h b cap n := by
  obtain ⟨W,hw,hs,he⟩ := hc.tree
  have wire := hq.connected hw ha hs
  have hlen := card_insert_le y (tipset g a A)
  have := tipset_size g a A
  have := Nat.mul_le_mul_right Grades.width hc.bound
  exact offer_of_wire hm hc.sub hc.bound (tipset_eq g a A) hc.ends
    (wire.relax (Subset.refl _) (by omega) he)

def machine (g : Net V E D) (a : I → Menu D) (S : Finset I) (p₀ : V → V → ℚ)
    (h b : ℚ) (cap n : ℕ) (u tax : I → ℚ) :=
  device (pieces g a S p₀ h b cap n) u tax

def green (g : Net V E D) (a : I → Menu D) (S : Finset I) (p₀ : V → V → ℚ)
    (h b : ℚ) (cap n : ℕ) (u : I → ℚ) :=
    ∀ j ∈ pieces g a S p₀ h b cap n, (∑ i ∈ j.2.2.1,u i) ≤ j.2.2.2

theorem Bundle.lane (hc : Bundle g a S q b cap x y A c)
    (hm : Models g pub pay a u S b)
    (hq : Ruler g q) (ha : ∀ v w,g.walk univ v w → jointPrice g p₀ h v w ≤ q v w)
    (hn : 4*(cap*Grades.width)+1 ≤ n)
    (hgreen : green g pub S p₀ h b cap n pay) (htax : ∀ i ∈ S,0 ≤ tax i) :
    ∃ d ≤ c+discount u tax A,Lane g pub (machine g pub S p₀ h b cap n pay tax) b x y A d := by
  obtain ⟨d,hd,hd'⟩ := hc.offer hm hq ha hn
  obtain ⟨e,he,he'⟩ := hc.flip.offer hm hq ha hn
  let f t := t-(∑ i ∈ A,pay i)+∑ i ∈ A,tax i
  let M := pieces g pub S p₀ h b cap n
  let i : ↥M := ⟨(x,y,A,d),hd'⟩
  let j : ↥M := ⟨(y,x,A,e),he'⟩
  have ha' : (∑ i ∈ A,pay i) ≤ d := hgreen _ hd'
  have ht : 0 ≤ ∑ i ∈ A,tax i := sum_nonneg fun _ hi => htax _ (hc.sub hi)
  have hp : 0 ≤ f d := add_nonneg (sub_nonneg.mpr ha') ht
  refine ⟨max (f d) (f e),?_,hc.take,(hm.roomy hc.sub hc.ends).base,hp.trans (le_max_left ..),?_,
    ⟨i,rfl,rfl,rfl,le_max_left ..⟩,⟨j,rfl,rfl,rfl,le_max_right ..⟩⟩
  · unfold discount f
    rw [sum_sub_distrib]
    apply max_le <;> linarith only [hd,he]
  · rcases le_total (f e) (f d) with h|h
    · exact ⟨i,(max_eq_left h).symm⟩
    exact ⟨j,(max_eq_right h).symm⟩

inductive PathBill (g : Net V E D) (a : I → Pouch D) (S : Finset I)
    (q : V → V → ℚ) (u tax : I → ℚ) (b : ℚ) (cap : ℕ) :
    V → V → Finset I → ℚ → Prop
  | plain {x y : V} (h : g.walk univ x y) :
    PathBill g a S q u tax b cap x y ∅ (q x y)
  | unit {x y : V} {A : Finset I} {c : ℚ} (h : Bundle g a S q b cap x y A c) :
    PathBill g a S q u tax b cap x y A (c+discount u tax A)
  | join {x y z : V} {A B : Finset I} {c d : ℚ}
      (f : PathBill g a S q u tax b cap x y A c) (g' : PathBill g a S q u tax b cap y z B d)
      (hd : Disjoint A B) : PathBill g a S q u tax b cap x z (A ∪ B) (c+d)
  | raise {x y : V} {A : Finset I} {c d : ℚ}
      (f : PathBill g a S q u tax b cap x y A c) (hd : c ≤ d) :
      PathBill g a S q u tax b cap x y A d

theorem PathBill.make (hl : PathBill g a S q u tax b cap x y A c)
    (hm : Models g pub pay a u S b)
    (hq : Ruler g q) (ha : ∀ v w,g.walk univ v w → jointPrice g p₀ h v w ≤ q v w)
    (hn : 4*(cap*Grades.width)+1 ≤ n)
    (hgreen : green g pub S p₀ h b cap n pay) (htax : ∀ i ∈ S,0 ≤ tax i) :
    BidsAt g pub (machine g pub S p₀ h b cap n pay tax) q b x y A c := by
  induction hl with
  | plain h => exact (ChainBid.direct h).up le_rfl
  | unit h =>
    obtain ⟨_,he,hh⟩ := h.lane hm hq ha hn hgreen htax
    exact (hh.show_bid hq).up he
  | join _ _ hd ih ik =>
    obtain ⟨_,hc,hc'⟩ := ih
    obtain ⟨_,hd',ht⟩ := ik
    exact (hc'.glue ht hq hd).more (add_le_add hc hd')
  | raise _ he ih => exact ih.more he

structure Promotes (g : Net V E D) (a : I → Pouch D) (S : Finset I)
    (q q' : V → V → ℚ) (u tax : I → ℚ) (b : ℚ) (cap : ℕ) : Prop where
  prior : Ruler g q
  next : Ruler g q'
  lower : ∀ x y A c,PathBill g a S q u tax b cap x y A c → q' x y ≤ c+4*b


/-- The same two price functions work for all admissible realized choices. -/
structure OffersAll (g : Net V E D) (pub : I → Menu D) (S : Finset I)
    (q q' : V → V → ℚ) (pay tax : I → ℚ) (b : ℚ) (cap : ℕ) : Prop where
  prior : Ruler g q
  next : Ruler g q'
  each : ∀ f v, Models g pub pay f v S b → Promotes g f S q q' v tax b cap

namespace Level
variable (l : Level S tax h)

theorem speaks (hn : 1 ≤ n) (g : Net V E D) (a : I → Menu D) (b : ℚ) (cap : ℕ)
    (u tax : I → ℚ) (ha : ∀ v w,g.walk univ v w → jointPrice g p₀ h v w ≤ q v w) :
    Speaks g (machine g a S p₀ h b cap n u tax) S q := by
  constructor
  · intro j
    exact (in_pieces.mp j.property).1
  intro x y hw
  obtain ⟨d,hd,he⟩ := ordinary_in (q:=p₀) (a:=a) (S:=S) (b:=b) (h:=h) cap hn hw
  exact ⟨⟨(x,y,∅,d),he⟩,rfl,rfl,rfl,by
    simpa [machine,device] using hd.trans (ha x y hw)⟩

theorem extend (hq : Ruler g q) (ha : ∀ v w,g.walk univ v w → jointPrice g p₀ h v w ≤ q v w)
    (hl : 4*(l.width*Grades.width)+1 ≤ l.legs)
    (hgreen : green g pub S p₀ h l.radius l.width l.legs pay) :
    ∃ q',OffersAll g pub S q q' pay tax l.radius l.width ∧
      ∀ v w,g.walk univ v w → jointPrice g (l.cost g pub p₀ pay) (4*l.radius) v w ≤ q' v w := by
  let dev := machine g pub S p₀ h l.radius l.width l.legs pay tax
  have hs : Speaks g dev S q := speaks l.positive g pub l.radius l.width pay tax ha
  refine ⟨extendedPrice pub dev l.radius hq,
    ⟨hq,extended_ok pub dev l.nonnegative hq,?_⟩,fun _ _ hw => hs.mapped pub l.mem hq _ hw⟩
  intro a u hc
  refine ⟨hq,extended_ok pub dev l.nonnegative hq,?_⟩
  exact fun _ _ _ _ hb => (min_le_right ..).trans
    (add_le_add (BidsAt.floor (hb.make hc hq ha hl hgreen
      (fun _ hi => l.base.trans (l.full _ hi))) hq) le_rfl)
end Level
end
end R65.Supply.Sale
