import RP.SF165.Supply.Menu
import RP.SF167.TaskCheck

/-! Locked options are guessed as a bounded set of (row, choice) pairs.
If a record mentions the same ID more than once, only its first mode is
used. All occurrences of that ID disappear from the remaining pool. -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (picks in_picks)
open scoped Classical

variable {V E D I : Type} [DecidableEq I] [DecidableEq D] [QCode I] [QCode D]
    {a : I → Menu D} {L S K : Finset I} {z : I → Option D} {i : I}
    {X : Finset (I × Option D)} {k : ℕ}

def candidates (a : I → Menu D) (S : Finset I) :=
  S.biUnion fun i => (a i).choices.toFinset.image fun j => (i,j)
def range (a : I → Menu D) (S : Finset I) (k : ℕ) :=
  picks (candidates a S) k

def ids (X : Finset (I × Option D)) := X.image Prod.fst

def selectedBy (X : Finset (I × Option D)) (i : I) :=
  (((X.filter fun p => p.1=i).serial.head?).map Prod.snd).getD none

omit [QCode D] [QCode I] in
theorem offered {m : Option D} : (i,m) ∈ candidates a S ↔ i ∈ S ∧ m ∈ (a i).choices := by
  simp only [candidates,mem_biUnion,mem_image,List.mem_toFinset,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,z,hz,h1,h2⟩
    subst j m
    exact ⟨hj,hz⟩
  rintro ⟨hi,hm⟩
  exact ⟨i,hi,m,hm,rfl,rfl⟩

omit [QCode D] [QCode I] in
theorem all_ids (hX : X ∈ range a S k) : ids X ⊆ S := by
  intro i hi
  obtain ⟨⟨i,j⟩,hj,rfl⟩ := mem_image.mp hi
  exact (offered.mp ((in_picks.mp hX).1 hj)).1

theorem permitted (hX : X ∈ range a S k) (i : I) :
    selectedBy X i ∈ (a i).choices := by
  unfold selectedBy
  cases hp : (X.filter fun p => p.1=i).serial.head? with
  | none => exact (a i).normal
  | some p =>
    have ha := mem_filter.mp (mem_serial.mp (List.mem_of_mem_head? hp))
    obtain ⟨h1,h2⟩ := ha
    subst i
    exact (offered.mp ((in_picks.mp hX).1 h1)).2

def declared (K : Finset I) (z : I → Option D) := K.image fun i => (i,z i)

omit [QCode D] [QCode I] in
theorem all_declared (K : Finset I) (z : I → Option D) :
    ids (declared K z)=K := by
  rw [ids,declared,image_image]
  exact image_id

omit [QCode D] [QCode I] in
theorem admissible_lock (hs : K ⊆ S) (hc : K.card ≤ k)
    (ht : ∀ i ∈ K,z i ∈ (a i).choices) : declared K z ∈ range a S k := by
  refine in_picks.mpr ⟨?_,card_image_le.trans hc⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact offered.mpr ⟨hs hi,ht i hi⟩

theorem stored (z : I → Option D) (hi : i ∈ K) :
    selectedBy (declared K z) i = z i := by
  have h1 : ((declared K z).filter fun p => p.1=i)={(i,z i)} := by
    ext p
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hp,rfl⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      rfl
    rintro rfl
    exact ⟨mem_image_of_mem _ hi,rfl⟩
  unfold selectedBy
  rw [h1]
  cases hs : ({(i,z i)} : Finset (I × Option D)).serial.head? with
  | none =>
    have hmem := mem_serial.mpr (mem_singleton_self (i,z i))
    rw [List.head?_eq_none_iff.mp hs] at hmem
    contradiction
  | some p =>
    have he := mem_singleton.mp (mem_serial.mp (List.mem_of_mem_head? hs))
    subst p
    rfl

def packet (a : I → Menu D) (z : I → Option D) (i : I) := (a i).packet (z i)

omit [QCode D] [QCode I] [DecidableEq I] in
theorem collect_eq {z' : I → Option D} (hz : ∀ i ∈ K,z i = z' i) :
    Pouch.collected (packet a z) K = Pouch.collected (packet a z') K := by
  apply biUnion_congr rfl
  intro i hi
  rw [packet,packet,hz _ hi]

omit [QCode D] [QCode I] [DecidableEq I] [DecidableEq D] in
theorem actual_eq (a : I → Menu D) (u : I → ℚ) {z' : I → Option D}
    (hz : ∀ i ∈ K,z i = z' i) :
    ∑ i ∈ K,actual a u z i = ∑ i ∈ K,actual a u z' i := by
  apply sum_congr rfl
  intro i hi
  rw [actual,actual,hz _ hi]

end
end R65.Supply.Sale
