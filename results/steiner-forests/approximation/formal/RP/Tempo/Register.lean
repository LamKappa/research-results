import RP.Tempo.Alphabet
namespace Tempo
open QCode Finset R85 Parcel
variable {I : Type} {D : I → Type} [∀ i,QCode (D i)]
    [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    {m : Scale} {x : I → Word} {A : ∀ i, Finset (D i)}
    {S H : ∀ i, Finset (Mask (D i))}

theorem Ready.screen (hu : Ready m x (fun i => (univ:Finset (D i))))
    (ha : Ready m x A) (hs : Ready m x S) (k : ℕ) (hk : ∀ i,(S i).card ≤ k) :
    Judge m x (fun i => Parcel.screen (A i) (S i)) := by
  apply (hu.alphabet hs k hk).forAll
  intro J j y r v hv _
  have hz := (ha.via r).forAll (fun i d => v i d = 0) fun t _ hd _ =>
    ((hu.via (r.comp t)).readTable (hv.via t) hd).eq (Ready.fixed _ _ 0)
  exact hz.imp (hv.eq ((hu.via r).zeroVec))

theorem Ready.bases (hu : Ready m x (fun i => (univ:Finset (D i))))
    (hh : Ready m x H) (k : ℕ) :
    Ready m x (fun i => baseList (H i) k) := by
  let L := fun i => Parcel.bounded (univ:Finset (D i)) k ×ˢ Parcel.bounded (H i) k
  have hl : Ready m x L := (hu.bounded k).productSet (hh.bounded k)
  have h₀ := hl.keep (fun _ a => Parcel.screen a.1 a.2)
    fun r _ ht hm => (hu.via r).screen ht.proj1 ht.proj2 k
      (fun i => (bounded_iff.mp (mem_product.mp (hm i)).2).2)
  apply h₀.image
  intro J j y r t ht hm
  have hk : ∀ i,(t i).2.card ≤ k := fun i =>
    (bounded_iff.mp (mem_product.mp (mem_filter.mp (hm i)).1).2).2
  have he := (hu.via r).alphabet ht.proj2 k hk
  exact ht.proj1.zip ((hh.via r).keep _ (fun s _ hz _ => hz.setMem (he.via s)))

theorem Ready.clear (hu : Ready m x (fun i => (univ:Finset (D i))))
    (ha : Ready m x A) (hs : Ready m x S) :
    Ready m x (fun i => clearBase (A i) (S i)) :=
  hs.keep _ fun r _ hz _ => (ha.via r).forAll _ fun t _ hd _ =>
    ((hu.via (r.comp t)).readTable (hz.via t) hd).eq (Ready.fixed _ _ 0)
end Tempo

namespace Tempo
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R85.Parcel

theorem Public.entries (hh : Public m x g P h) (M : Setup) :
    Ready m x (fun i => Parcel.entries (g i) (P i) (h i) M) := by
  apply (hh.graph.names.bases hh.labels (M.b*M.n)).image
  intro J j y r v hv _
  exact hv.proj1.zip (hv.proj2.keep _ fun t _ ha _ =>
    ((hh.via (r.comp t)).rights periods ha).sub (hv.proj2.via t))

end Tempo
