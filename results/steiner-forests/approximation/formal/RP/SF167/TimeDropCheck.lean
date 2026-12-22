import RP.SF167.TimeBreaks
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

variable [∀ i,DecidableEq (G i)]
namespace Given
variable (hg : Given m x g) (hf : CanCall m x f) (hd : Circuit m x dev)
    (hu : CanCall m x U) (hc : Ready m x c) (hs : Ready m x S)
    (hw : Ready m x A) (ha : Ready m x a) (hl : Ready m x l)
include hg hf hd hu hc hs hw ha hl
omit [(i : I) → DecidableEq (D i)] in
theorem qualifies (he : Ready m x cut) :
    Judge m x (fun i => Dispatch.qualifies (dev i) (U i) (c i) (A i) (a i) (l i) (cut i)) := by
  have hz := hd.dst.atValue he.proj1.proj2.proj1
  have hr := hg.pay (hg.pay hw ha he.proj2) he.proj2 hz
  have ht := hg.diffFee hu hw hr
  have hx := hg.bonus hf hr hz (hd.tags he.proj1.proj2.proj2) hc
  have hd' := (hd.fee.atValue he.proj1.proj1).add (hd.value.atValue he.proj1.proj2.proj1)
  have hh := hg.bonus hf hw ha (hd.tags hl) hc
  have hj := ((Ready.fixed m x (4:ℚ)).mul hc).mul (hg.diffRoots hs hw hr)
  exact (hg.can hr.material ha hz).and ((hg.can hr.material ha he.proj2).and
    ((ht.add hx).ratLe ((hd'.add hh).add hj)))

omit [(i : I) → DecidableEq (D i)] in
theorem shortcuts :
    Ready m x (fun i => Dispatch.shortcuts (dev i) (U i) (c i) (A i) (a i) (l i)) :=
  (hl.breaks.pairList hg.points.serial).filter _ fun r _ he _ =>
    (hg.via r).qualifies (hf.via r) (hd.via r) (hu.via r) (hc.via r)
      (hs.via r) (hw.via r) (ha.via r) (hl.via r) he
end Given
end Tempo
