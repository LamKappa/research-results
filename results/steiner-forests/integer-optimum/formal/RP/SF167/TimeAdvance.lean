import RP.SF167.TimeStepCost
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
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}

variable {s : ∀ i,Road.Stamp (T i)} {u : ∀ i,V i} {num : I → ℕ} {C : Dial}
    {job : ∀ i,Job (V i) (T i)} {bag : ∀ i,List (Job (V i) (T i))}
    {item : ∀ i,Spec (V i) (T i)} {z : ∀ i,Frame (g i) (f i) (S i)}

namespace Lane
variable (h : Lane m x g f Y U C)
include h


theorem push (hs : Ready m x S) (hw : Ready m x A) (hi : Ready m x job) :
    Ready m x (fun i => Road.push (Y i) (U i) C (A i) (job i)) := by
  apply hi.bySum
  · intro J j y r z hz he
    exact ((h.via r).startOne (hw.via r) hz.proj1 hz.proj2.proj1 hz.proj2.proj2).change
      fun i => by rw [he];rfl
  intro J j y r z hz he
  apply hz.bySum
  · intro K k w t b hb eq
    exact ((h.via (r.comp t)).attachOne (hw.via (r.comp t)) hb.proj1 hb.proj2.proj1
      hb.proj2.proj2).change fun i => by rw [he,eq];rfl
  intro K k w t b hb eq
  apply hb.bySum
  · intro L l a v o ho hv
    have p := (r.comp t).comp v
    exact ((h.via p).returnTo (hw.via p) (hs.via p) ho.proj1 ho.proj2.proj1
      ho.proj2.proj2.proj1 ho.proj2.proj2.proj2.proj1 ho.proj2.proj2.proj2.proj2).change
        fun i => by rw [he,eq,hv];rfl
  intro L l a v o ho hv
  have p := (r.comp t).comp v
  have hm := (h.graph.via p).claim (h.pouch.via p) (hs.via p) (hw.via p) ho
  exact (hm.zip (Ready.nil ..)).change fun i => by rw [he,eq,hv];rfl

theorem tick (hs : Ready m x S) (hz : Ready m x z) :
    Ready m x (fun i => Road.next (Y i) (U i) C (z i)) := by
  apply hz.proj2.byList
  · exact fun r he => (hz.via r).change fun i => by rw [Road.next,he]
  intro J j y r v l hv hl he
  have hu := (h.via r).push (hs.via r) (hz.proj1.via r) hv
  exact (hu.proj1.zip (hu.proj2.append hl)).change fun i => by rw [Road.next,he];rfl
end Lane
end Tempo
