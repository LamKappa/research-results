import RP.SF167.TimeTapes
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


omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.send (hs : Ready m x bs) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Road.send (bs i) (a i) (b i)) :=
  (hs.zip (ha.zip hb)).left _

omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.resume (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b)
    (hu : Ready m x u) (hn : Ready m x num) :
    Ready m x (fun i => Road.resume (s i) (a i) (b i) (u i) (num i)) :=
  (((hs.zip (ha.zip (hb.zip (hu.zip hn)))).left _).right _).right _

omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.link (hs : Ready m x s) (hv : Ready m x v) :
    Ready m x (fun i => Road.link (s i) (v i)) :=
  ((hs.zip hv).left _).right _

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.mark (V : I → Type) [∀ i,QCode (V i)] (hm : Ready m x M) :
    Ready m x (fun i => Road.mark (V i) (M i)) :=
  ((hm.right _).right _).right _

structure Lane (m : Scale) (x : I → Word) (g : ∀ i,Net (V i) (E i) (D i))
    (f : ∀ i,T i → Pouch (D i)) (Y U : ∀ i,T i → ℚ) (_C : Dial) : Prop where
  graph : Given m x g
  pouch : CanCall m x f
  rates : CanCall m x Y
  prizes : CanCall m x U

namespace Lane
variable (h : Lane m x g f Y U C)
include h

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem via (r : Refines m x y j) :
    Lane m y (fun i => g (j i)) (fun i => f (j i)) (fun i => Y (j i)) (fun i => U (j i)) C :=
  ⟨h.graph.via r,h.pouch.via r,h.rates.via r,h.prizes.via r⟩

theorem costs (hs : Ready m x bs) :
    Ready m x (fun i => Road.quotes (g i) (f i) (Y i) (U i) C (bs i)) :=
  h.graph.quotes h.pouch h.rates h.prizes C hs

theorem strip (hs : Ready m x s) :
    Ready m x (fun i => Road.strip (g i) (f i) (Y i) (U i) C (s i)) :=
  h.graph.primitive h.pouch h.rates C hs.proj1.proj1 hs.proj1.proj2 (h.costs hs.proj2)

omit [(i : I) → DecidableEq (D i)] in
theorem drive (s : ∀ i,Road.Stamp (T i)) :
    Circuit m x (fun i => Road.drive (g i) (f i) (Y i) (U i) C (s i)) :=
  h.prizes.device h.rates.allowance _

theorem track (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Road.track (g i) (f i) (Y i) (U i) C (s i) (a i) (b i)) :=
  h.graph.points.routeList (h.strip hs) h.prizes h.rates C hs.proj1.proj2 ha hb

theorem legs (hs : Ready m x s) (hi : Ready m x item) :
    Ready m x (fun i => Road.legs (g i) (f i) (Y i) (U i) C (s i) (item i)) :=
  (h.graph.pointer h.pouch (h.costs hs.proj2) (hs.proj1.proj1.top h.rates C)
    (hs.proj1.proj2.radius h.rates C) (lengthBound C)
      hi.proj1 hi.proj2.proj1 hi.proj2.proj2.proj1 hi.proj2.proj2.proj2).proj2

theorem unpack (hs : Ready m x s) (hi : Ready m x item) :
    Ready m x (fun i => Road.unpack (g i) (f i) (Y i) (U i) C (s i) (item i)) :=
  ((h.legs hs hi).map _ fun r _ hv _ => (hs.via r).link hv).append
    (hi.proj2.proj2.proj1.mark V).unit

end Lane
end Tempo
