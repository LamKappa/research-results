import RP.SF165.Supply.Books

/-! Actual readouts determine one feasible star cover on the original
pivot endpoints. Each color constant on that cover is realized on the
pivots by a color constant on the disjoint physical measurements. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

variable {L : Finset E} {l : V → Bit} {X : Finset V}

def Identifies (g : Net V E D) (P L : Finset E) (R : Finset D) (B : Finset (Mask D)) :=
  ∀ z ∈ rows id B,∀ l,g.closed (P ∪ L) l → (∀ d ∈ R,z d=g.sig l d) → z=0

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
     [DecidableEq V] [DecidableEq D] in
theorem Identifies.sub (hr : Identifies g P L R B) (h : S ⊆ B) :
    Identifies g P L R S := fun z hz => hr z (rows_mono id h hz)

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
     [DecidableEq V] [DecidableEq D] in
theorem Identifies.of_measure {X : Type} [Zero X] (M : Mask D → X)
    (hs : ∀ z w, (∀ d ∈ R,z d=w d) → M z=M w)
    (hi : ∀ z ∈ rows id B,M z=0 → z=0)
    (hp : ∀ l,g.closed (P ∪ L) l → M (g.sig l)=0) :
    Identifies g P L R B := fun z hz _ hl he => hi z hz ((hs _ _ he).trans (hp _ hl))

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
     [DecidableEq V] [DecidableEq D] in
theorem Identifies.bits {X : Type} (M : Mask D → X → Bit) (S : X → Finset E)
    (hs : ∀ z w, (∀ d ∈ R,z d=w d) → M z=M w)
    (hi : ∀ z ∈ rows id B,M z=0 → z=0)
    (hp : ∀ l,g.closed P l → ∀ x,M (g.sig l) x=∑ e ∈ S x,g.jump l e)
    (hu : ∀ x,S x ⊆ L) : Identifies g P L R B := by
  apply Identifies.of_measure M hs hi
  intro l hl
  have he := g.closed_union.mp hl
  funext x
  rw [hp _ he.1]
  exact sum_eq_zero fun _ ht => sub_eq_zero.mpr (he.2 _ (hu _ ht))

def marker (X A : Finset V) (x : V) :=
  if he : (X ∩ A).Nonempty then he.choose else x

def stars (g : Net V E D) (P L : Finset E) (R : Finset D) :=
  (g.important R).image fun x => (x,marker (g.important R) (g.block (P ∪ L) x) x)

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D] [DecidableEq E]
     [DecidableEq D] in
theorem mark_in {A : Finset V} (hx : x ∈ X) (ha : x ∈ A) :
    marker X A x ∈ X ∧ marker X A x ∈ A := by
  have he : (X ∩ A).Nonempty := ⟨x,mem_inter.mpr ⟨hx,ha⟩⟩
  rw [marker,dite_eq_left he]
  exact mem_inter.mp he.choose_spec

omit [QCode V] [QCode E] [QCode D] [Fintype D] [DecidableEq D] in
theorem star_size (g : Net V E D) (P L : Finset E) (R : Finset D) :
    (stars g P L R).card ≤ 2*R.card :=
  card_image_le.trans (g.important_bound _)

omit [QCode V] [QCode E] [QCode D] [Fintype D] [DecidableEq D] in
theorem star_inside (g : Net V E D) (P L : Finset E) (R : Finset D) :
    Inside g R (stars g P L R) := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact ⟨hx,(mark_in hx (g.block_self ..)).1⟩

omit [QCode V] [QCode E] [QCode D] [Fintype D] [DecidableEq D] in
theorem star_valid {v : V × V} (hv : v ∈ stars g P L R) :
    g.walk (P ∪ L) v.1 v.2 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact g.walk_symm (g.in_block.mp (mark_in hx (g.block_self ..)).2)

def paint (X : Finset V) (l : V → Bit) (A : Finset V) :=
  if he : (X ∩ A).Nonempty then l he.choose else 0

omit [QCode V] [QCode E] [QCode D] [Fintype D] [DecidableEq D] in
theorem colored (ha : Together (stars g P L R) l) (hx : x ∈ g.important R) :
    paint (g.important R) l (g.block (P ∪ L) x)=l x := by
  have hz := (ha _ (mem_image_of_mem _ hx)).symm
  have he : (g.important R ∩ g.block (P ∪ L) x).Nonempty :=
    ⟨x,mem_inter.mpr ⟨hx,g.block_self ..⟩⟩
  rw [paint,dite_eq_left he]
  change l he.choose=l x
  simpa only [marker,dite_eq_left he] using hz

omit [QCode V] [QCode E] [QCode D] [Fintype D] [DecidableEq D] in
theorem Identifies.star (hr : Identifies g P L R B) :
    Reads g R (stars g P L R) B := by
  intro z hz l ha he
  apply hr z hz (fun x => paint (g.important R) l (g.block (P ∪ L) x))
  · exact fun _ ht => congrArg _ (g.block_eq.mpr (g.walk_edge ht))
  intro d hd
  have hx := g.important_ends hd
  rw [he _ hd,R67.Net.sig,R67.Net.sig,colored ha hx.1,colored ha hx.2]

end
end R65.Supply.Pins
