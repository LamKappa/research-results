import RP.SF167.License
import RP.Ticket.Tape
namespace R67.Parcel
open Finset Port
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S T B L : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D} {n t : ℕ} {u v : Prices D} {r : ℚ}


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
open Sweep
variable [QCode D] {z : Page (Mask D) D}

def sheets (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ) :=
  let A := Badge.displayed g P h n
  let B := sourceRights g P h
  let m := Badge.cap periods+1
  Tickets.fast (Tickets.replicas A B) Prod.snd (2*n*m) ((m+1)*periods)
omit [DecidableEq D] in
theorem sheets_eq (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ) :
    sheets g P h n=Badge.sheets g P h periods n := Tickets.fast_equal ..

def choose (d : D) (S : Finset D) : Pouch D :=
  Pouch.fill (S.serial.head?.getD d) S

omit [Fintype D] in
theorem values (d : D) (hs : A.Nonempty) (ha : A.card ≤ Sweep.width) :
    (choose d A).items=A := by
  apply Pouch.values _ ha
  apply mem_serial.mp
  have hn : A.serial ≠ [] := fun he => hs.ne_empty (serial_eq_nil.mp he)
  cases ht : A.serial with
  | nil => contradiction
  | cons a l => simp

abbrev shortlist (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ)
    (z : Page (Mask D) D) := Badge.buyers g P h periods n z

def display (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ)
    (z : Page (Mask D) D) (d : D) : ListOf D :=
  ⟨filterPairs (Badge.displayed g P h n) (sourceRights g P h) z.kept,fun i => choose d (shortlist g P h n z i)⟩

omit [QCode D] in
theorem sparse_recheck (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ)
    (z : Page (Mask D) D) :
    filterPairs (Badge.displayed g P h n) (sourceRights g P h) z.kept =
      Badge.available g P h periods n z := by
  ext i
  simp only [Badge.available,Tickets.filled,filterPairs,sourceRights,mem_filter]

theorem display_rules {j : ℕ} (hh : g.Progress P g.cost h) (hj : j < visits)
    (hz : z ∈ sheets g P h (indexAt j)) (d : D) :
    let n := indexAt j
    let b := display g P h n z d
    Law g P h b ∧ b.enabled ⊆ Badge.displayed g P h n ∧
      ∀ i ∈ b.enabled,(b.packet i).items=shortlist g P h n z i ∧
      (b.packet i).items.card ≤ Badge.quota periods n := by
  intro n b
  rw [sheets_eq] at hz
  have hn : 0<n := lt_of_lt_of_le (by decide : 0<2) (index_low j)
  obtain ⟨h1,h2,h3⟩ := (Badge.submitted hh Sweep.positive hn).2.2.2 z hz
  have ha' : b.enabled=Badge.available g P h visits n z := sparse_recheck ..
  rw [←ha'] at h1 h2 h3
  have ha : Badge.quota periods n ≤ Sweep.width :=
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
    exact fun j hj => hx _ ((rows_mono id (show S ⊆ S.biUnion (Badge.wanted g P h periods) from
      fun i hi => mem_biUnion.mpr ⟨i,hi,Badge.wanted_main _⟩)) hj)
  intro i hi k
  apply (h2 _ hi).2.2 _
  have hw := Pouch.has (b.packet i) k
  rw [he _ hi] at hw
  exact hw
end
end R67.Parcel
