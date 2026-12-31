import RP.SF165.Supply.Pouches
import RP.SF167.Quoted

/-! Public tables and the C16 full-diameter condition for priority rows. -/
namespace R65.Supply
open Finset
open R67 hiding Width Pouch center packSize
open R67.Port
open R67.Parcel (Prices rights plain_set filterPairs prepaid closeBy closeBy_iff)
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S T B L : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D} {n t : ℕ} {u v : Prices D} {r : ℚ}

abbrev sourceRights (g : Net V E D) (P : Finset E) (h : History E) := Badge.wanted g P h Grades.visits
structure ListOf (D : Type) where
  enabled : Finset (Mask D)
  packet : Mask D → Pouch D

variable {b : ListOf D}

structure Law (g : Net V E D) (P : Finset E) (h : History E) (b : ListOf D) : Prop where
  listed : b.enabled ⊆ g.labels P h
  all : ∀ S ⊆ b.enabled,Resolves (Pouch.collected b.packet S) (S.biUnion (rights g P h))
  marks : ∀ i ∈ b.enabled,∀ k,i (b.packet i k) ≠ 0

def ListOf.primary (b : ListOf D) (g : Net V E D) (P : Finset E) (h : History E) : ListOf D :=
  ⟨b.enabled.filter (fun i => 1<g.x P h i),fun i _ => b.packet i center⟩

variable {b : ListOf D}
theorem Law.primary (hh : g.Progress P g.cost h) (hb : Law g P h b) :
    Law g P h (b.primary g P h) := by
  refine ⟨(filter_subset ..).trans hb.listed,?_,fun i hi _ =>
    hb.marks _ (mem_filter.mp hi).1 center⟩
  intro S hs
  let a := fun i => b.packet i center
  have he : Pouch.collected (b.primary g P h).packet S=S.image a := by
    ext d
    rw [Pouch.enters,mem_image]
    constructor
    · rintro ⟨i,hi,j,hd⟩; exact ⟨i,hi,hd⟩
    rintro ⟨i,hi,hd⟩
    exact ⟨i,hi,center,hd⟩
  have hsub : S ⊆ b.enabled := fun i hi => (mem_filter.mp (hs hi)).1
  have hp : ∀ i ∈ S,1<g.x P h i := fun i hi => (mem_filter.mp (hs hi)).2
  have hw : Optional ∅ a S := by
    intro i hi
    refine ⟨hb.marks _ (hsub hi) center,by simp,?_⟩
    intro j hj hn
    by_contra hx
    exact hn (Net.exclusive hh (hb.listed (hsub hi)) (hb.listed (hsub hj)) (hp i hi) (hp j hj)
      hx (hb.marks _ (hsub hj) center))
  rw [he,rights,Badge.heads hp]
  simpa only [empty_union] using (Resolves.empty ∅).optional hw Subset.rfl

open Tickets (Page)
open Grades
variable [QCode D] {z : Page (Mask D) D}

def sheets (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ) :=
  let A := Badge.displayed g P h n
  let B := sourceRights g P h
  let m := Badge.cap Grades.visits+1
  Tickets.fast (Tickets.replicas A B) Prod.snd (2*n*m) ((m+1)*Grades.visits)
omit [DecidableEq D] in
theorem sheets_eq (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ) :
    sheets g P h n=Badge.sheets g P h Grades.visits n := Tickets.fast_equal ..

def choose (d : D) (S : Finset D) : Pouch D :=
  Pouch.fill (S.serial.head?.getD d) S

omit [Fintype D] in
theorem values (d : D) (hs : A.Nonempty) (ha : A.card ≤ Grades.width) :
    (choose d A).items=A := by
  apply Pouch.values _ ha
  apply mem_serial.mp
  have hn : A.serial ≠ [] := fun he => hs.ne_empty (serial_eq_nil.mp he)
  cases ht : A.serial with
  | nil => contradiction
  | cons a l => simp

abbrev shortlist (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ)
    (z : Page (Mask D) D) := Badge.buyers g P h Grades.visits n z

def display (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ)
    (z : Page (Mask D) D) (d : D) : ListOf D :=
  ⟨filterPairs (Badge.displayed g P h n) (sourceRights g P h) z.kept,fun i => choose d (shortlist g P h n z i)⟩

omit [QCode D] in
theorem sparse_recheck (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ)
    (z : Page (Mask D) D) :
    filterPairs (Badge.displayed g P h n) (sourceRights g P h) z.kept =
      Badge.available g P h Grades.visits n z := by
  ext i
  simp only [Badge.available,Tickets.filled,filterPairs,sourceRights,mem_filter]

theorem display_rules {j : ℕ} (hh : g.Progress P g.cost h) (hj : j < visits)
    (hz : z ∈ sheets g P h (indexAt j)) (d : D) :
    let n := indexAt j
    let b := display g P h n z d
    Law g P h b ∧ b.enabled ⊆ Badge.displayed g P h n ∧
      ∀ i ∈ b.enabled,(b.packet i).items=shortlist g P h n z i ∧
      (b.packet i).items.card ≤ Badge.quota Grades.visits n := by
  intro n b
  rw [sheets_eq] at hz
  have hn : 0<n := lt_of_lt_of_le (by decide : 0<2) (index_low j)
  obtain ⟨h1,h2,h3⟩ := (Badge.submitted hh Grades.positive hn).2.2.2 z hz
  have ha' : b.enabled=Badge.available g P h visits n z := sparse_recheck ..
  rw [←ha'] at h1 h2 h3
  have ha : Badge.quota Grades.visits n ≤ Grades.width :=
    (Nat.le_succ _).trans (width_upper hj)
  have he (i) (hi : i ∈ b.enabled) : (b.packet i).items=shortlist g P h n z i :=
    values d (h2 i hi).2.1 ((h2 i hi).1.trans ha)
  refine ⟨⟨fun i hi => (mem_filter.mp (h1 hi)).1,?_,?_⟩,h1,
    fun i hi => ⟨he _ hi,(he _ hi) ▸ (h2 _ hi).1⟩⟩
  · intro S hs
    have eq : Pouch.collected b.packet S=S.biUnion (shortlist g P h n z) :=
      biUnion_congr rfl fun i hi => he i (hs hi)
    rw [eq]
    have hx := h3 ∅ ∅ (Resolves.empty ∅) S hs (by simp)
    rw [empty_union,empty_union] at hx
    rw [plain_set]
    exact fun j hj => hx _ ((rows_mono id (show S ⊆ S.biUnion (Badge.wanted g P h Grades.visits) from
      fun i hi => mem_biUnion.mpr ⟨i,hi,Badge.wanted_main _⟩)) hj)
  intro i hi k
  apply (h2 _ hi).2.2 _
  have hw := Pouch.has (b.packet i) k
  rw [he _ hi] at hw
  exact hw

def explicitEnd (g : Net V E D) (d : D) (t : Bool) :=
  if t then (g.ask d).2 else (g.ask d).1

/-- Priority rows keep the same registered packet. Their distance test
also includes every possible one-name replacement. -/
def ports (g : Net V E D) (P : Finset E) (h : History E) (b : ListOf D) (i : Mask D) :=
  (b.packet i).items ∪
    (if Pricing.priority g P h i then (univ.filter fun d => i d ≠ 0) else ∅)

def localTest (g : Net V E D) (P : Finset E) (h : History E) (b : ListOf D)
    (i : Mask D) (q : ℚ) :=
  ∀ d ∈ ports g P h b i, ∀ e ∈ ports g P h b i, ∀ x z : Bool,
    (prepaid g P).within (explicitEnd g d x) (explicitEnd g e z) q

omit [QCode D] in
theorem main_port (g : Net V E D) (P : Finset E) (h : History E) (b : ListOf D)
    (i : Mask D) (j : Width) : b.packet i j ∈ ports g P h b i :=
  mem_union_left _ (Pouch.has _ _)

omit [QCode D] in
theorem extra_port (hp : Pricing.priority g P h i=true) (hi : i d≠0) :
    d ∈ ports g P h b i := by simp [ports,hp,hi]

def ListOf.near (g : Net V E D) (P : Finset E) (h : History E) (b : ListOf D) (r : ℚ) :=
  ∀ i ∈ b.enabled,localTest g P h b i (r*g.publicTime P h i)

omit [QCode D] in
theorem ListOf.near.mono (he : b.near g P h r) {r' : ℚ} (hr : r ≤ r') :
    b.near g P h r' := fun i hi d hd e he' x z => (he i hi d hd e he' x z).mono
      (mul_le_mul_of_nonneg_right hr (g.public_nn ..))

variable [Fintype E] {j₀ : ℕ}
def certify (g : Net V E D) (P : Finset E) (h : History E) (b : ListOf D)
    (i : Mask D) (q : ℚ) :=
  ∀ d ∈ ports g P h b i, ∀ e ∈ ports g P h b i, ∀ x z : Bool,
    closeBy (prepaid g P) (explicitEnd g d x) (explicitEnd g e z) q

def filterBy (g : Net V E D) (P : Finset E) (h : History E) (r : ℚ) (b : ListOf D) : ListOf D :=
  ⟨b.enabled.filter fun i => certify g P h b i (r*g.publicTime P h i),b.packet⟩

omit [QCode D] in
theorem accepted : i ∈ (filterBy g P h r b).enabled ↔
    i ∈ b.enabled ∧ localTest g P h b i (r*g.publicTime P h i) := by
  simp only [filterBy,mem_filter,certify,localTest,closeBy_iff]

omit [QCode D] in
theorem checked_distance (g : Net V E D) (P : Finset E) (h : History E) (r : ℚ) (b : ListOf D) :
    (filterBy g P h r b).near g P h r :=
  fun _ hi => (accepted.mp hi).2

omit [QCode D] in
theorem filter_law (hb : Law g P h b) : Law g P h (filterBy g P h r b) :=
  ⟨(filter_subset ..).trans hb.listed,
   fun _ hs => hb.all _ (hs.trans (filter_subset ..)), fun i hi => hb.marks i (mem_filter.mp hi).1⟩
def realList (g : Net V E D) (P : Finset E) (h : History E) (j : ℕ) (d : D)
    (z : Page (Mask D) D) :=
  filterBy g P h (limitAt (indexAt j)) (display g P h (indexAt j) z d)

theorem actual_list (hh : g.Progress P g.cost h) (hj : j₀<visits) (d : D)
    (hz : z ∈ sheets g P h (indexAt j₀)) :
    let b := realList g P h j₀ d z
    Law g P h b ∧ b.near g P h (limitAt (indexAt j₀)) ∧
     b.enabled ⊆ Badge.displayed g P h (indexAt j₀) ∧
     ∀ i ∈ b.enabled,(b.packet i).items.card ≤ Badge.quota Grades.visits (indexAt j₀) := by
  obtain ⟨h1,h2,h3⟩ := display_rules hh hj hz d
  exact ⟨filter_law h1,checked_distance g P h _ _,(filter_subset ..).trans h2,
    fun i hi => (h3 _ (mem_filter.mp hi).1).2⟩
def showList (hl : Law g P h b) : Pricing.Display g P h where
  eligible := b.enabled
  names i := (b.packet i).items
  first i := b.packet i center
  valid _ hi := hl.listed hi
  member i _ := Pouch.has _ _
  supported i hi _ hd := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hd
    exact hl.marks i hi k


omit [DecidableEq D] [Fintype E] in
theorem sheets_nonempty (hh : g.Progress P g.cost h) (j : ℕ) :
    0 < (sheets g P h (indexAt j)).length := by
  rw [sheets_eq]
  exact (Badge.submitted hh Grades.positive (lt_of_lt_of_le (by decide : 0<2) (index_low j))).1

end
end R65.Supply
