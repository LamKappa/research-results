import RP.SF167.TimeLineup
namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R67.Net Bucket

open Road
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}


theorem Ready.lineup (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Road.lineup C (Y i) (M i).card (M i)) := by
  have ht := hm.subsets.trail (f:=fun i => Dispatch.below C (Y i)) hm.serial hm
    (fun _ => Subset.rfl) (fun _ _ h => (lower_subset ..).trans h)
    (fun r _ hs _ => hs.below (hy.via r) C)
  have hz := ht.filter (fun _ S => S≠∅) (fun _ _ h _ => h.ne (Ready.vac ..))
  have hu := hz.map (fun i => layer C (Y i)) (fun u _ hs _ =>
    (hs.below (hy.via u) C).zip (hs.diff (hs.below (hy.via u) C)))
  exact hu.change fun i => by rw [length_serial]; rfl

theorem Ready.container (hs : Ready m x bs) :
    ∃ X : ∀ i,Finset (T i),Ready m x X ∧ ∀ i,Inside (X i) (bs i) := by
  refine ⟨_,hs.toSet.biUnion (fun _ z => z.1 ∪ z.2)
    (fun _ _ h _ => h.proj1.union h.proj2),?_⟩
  intro i z hz
  have hh : z.1 ∪ z.2 ⊆ (bs i).toFinset.biUnion (fun z => z.1 ∪ z.2) :=
    subset_biUnion_of_mem (fun z : Finset (T i) × Finset (T i) => z.1 ∪ z.2) (List.mem_toFinset.mpr hz)
  exact ⟨Subset.trans subset_union_left hh,Subset.trans subset_union_right hh⟩

theorem Given.quotes (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial) (hs : Ready m x bs) :
    Ready m x (fun i => Road.quotes (g i) (f i) (Y i) (U i) C (bs i)) := by
  obtain ⟨X,hx,he⟩ := hs.container
  obtain ⟨d,hd,h⟩ := hg.priceChart hx hy hu C
  let D := fun i => (d i).grow ((bs i).length*sweepCost C (X i).card)
  have hh : Small (fun i => m.size (x i)) (fun i => (D i).bits) :=
    hd.add ((Small.const _ 2).mul (hs.lengthBound.mul
      ((((Small.const _ 2).mul hx.setSize).add (Small.const _ 1)).mul (Small.const _ (units C)))))
  have hp := Capped.table hg.points (Capped.table hg.points (Capped.chart hh))
  have ht := hp.tame (l:=bs) (f:=fun i => rollPrice (g i) (f i) (Y i) (U i) C)
    (v:=fun i => Parcel.direct (g i)) (fun i t e a b =>
      ((h i).running (f i) ((he i).rest e.subset) a b).weaken
        (Nat.mul_le_mul_right _ e.length_le))
  exact hs.induct hg.directTable ht (fun r _ _ ha hb _ => (hg.via r).nextPrice
    (hf.via r) (hy.via r) (hu.via r) C ha.proj1 ha.proj2 hb)

theorem Given.quotePage (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial)
    (hm : Ready m x M) (hk : Ready m x keyOf) :
    Ready m x (fun i => (decks (g i) (f i) (Y i) (U i) C (M i) (keyOf i)).cost) := by
  apply (hg.quotes hf hy hu C ((hm.names hy C hk).lineup hy C)).change
  intro i
  dsimp only [decks]
  rw [Desk.memo_at _ _ (mem_serial.mpr (mem_univ _)),compute_eq,fees_layers]

end Tempo
