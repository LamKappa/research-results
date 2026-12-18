import RP.Tempo.Matrix
namespace Tempo.Matrix
open QCode Finset Tickets

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
def users (t : Page α β) := t.image Prod.fst
def choice (t : Page α β) (i : α) :=
  (t.filter (fun z => z.1=i)).biUnion Prod.snd
def lost (L : List (Page α β)) (i : α) :=
  (L.map fun t => if i ∈ users t then (0:ℚ) else 1).sum

theorem named_eq [QCode β] (Y : Finset β) (f : β → Finset α)
    (z : Selection α) {i : α} (hi : i ∈ z.kept) :
    choice (showOne Y f z) i = channel Y f z i := by
  ext j
  constructor
  · intro h
    obtain ⟨⟨a,S⟩,ht,hj⟩ := mem_biUnion.mp h
    obtain ⟨hu,(rfl : a=i)⟩ := mem_filter.mp ht
    exact (displayed_id _ _ _ a S |>.mp hu).2 ▸ hj
  intro h
  exact mem_biUnion.mpr ⟨(i,channel Y f z i),mem_filter.mpr
    ⟨(displayed_id ..).mpr ⟨hi,rfl⟩,rfl⟩,h⟩

theorem missed [QCode α] [QCode β] (Y : Finset β) (f : β → Finset α)
    (L : List (Selection α)) (i : α) :
    lost (L.map (showOne Y f)) i = Tickets.count L i := by
  simp [lost,users,visible_one,Tickets.count,misses,Function.comp_def]
end

namespace Input

def Promised (a : Input) (k : ℕ) := Tickets.small a.rows a.entry k

def Valid (a : Input) (k d : ℕ) (L : List (Page (Fin a.n) (Fin a.d))) : Prop :=
  L.length = 1+a.n*(2*d)^2 ∧
  (∀ i : Fin a.n,lost L i ≤ (L.length:ℚ)/d) ∧
  ∀ t ∈ L,
    (∀ i : Fin a.n,∀ J,(i,J) ∈ t ↔ i ∈ users t ∧ J=choice t i) ∧
    (∀ i ∈ users t, (choice t i).card ≤ Tickets.width k (2*d) ∧
        ∀ j ∈ choice t i, a.entry i j ≠ 0) ∧
    ∀ S ⊆ users t, RSF.Port.Resolves (S.biUnion (choice t)) (S.image a.entry)

theorem valid (a : Input) {k d : ℕ} (hk : a.Promised k) (hd : 0<d) :
    a.Valid k d (result k d a) := by
  obtain ⟨hl,hc,hv⟩ := all_subsets hk hd
  let Y := (univ : Finset (Fin a.d))
  let f := col a.rows a.entry
  rw [result,complete,fast_equal]
  refine ⟨?_,?_,?_⟩
  · rw [List.length_map,hl]
    simp [rows]
  · intro i
    rw [missed,List.length_map]
    exact hc i (mem_univ _)
  intro t ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  obtain ⟨_,h1,h2⟩ := hv z hz
  have hu : users (showOne Y f z)=z.kept := visible_one ..
  have he : ∀ i ∈ z.kept, choice (showOne Y f z) i = named a.rows a.entry z i :=
    fun _ hi => named_eq _ _ _ hi
  rw [hu]
  refine ⟨?_,fun i h => by rw [he _ h]; exact h1 i h,?_⟩
  · intro i J
    rw [displayed_id]
    by_cases h : i ∈ z.kept
    · rw [he i h];rfl
    simp [h]
  intro S hs
  have ht : S.biUnion (choice (showOne Y f z)) = S.biUnion (named a.rows a.entry z) :=
    biUnion_congr rfl fun _ h => he _ (hs h)
  rw [ht]
  exact h2 S hs
end Input
end Tempo.Matrix
