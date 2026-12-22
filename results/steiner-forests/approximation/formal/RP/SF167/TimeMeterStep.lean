import RP.SF167.TimeBoundQueue
import RP.SF167.TimeMeter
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


omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem Given.smallJob (hg : Given m x g) (hm : Ready m x M) :
    Capped m x (fun i (t : Job (V i) (T i)) => Road.fits (M i) t) := by
  have hv := Capped.uni hg.points
  have hh := hm.subsets
  have hu := hh.pair hh
  have hb := hu.list hm.setSize
  have ht := hu.pair hb
  have hn := Capped.nat (x:=x) (m:=m) (((Small.const _ 2).mul hm.setSize).add (Small.const _ 1))
  have hp := hv.pair hv
  have hc := hv.pair (hv.pair (hv.pair hn))
  apply ((hb.pair hp).sum ((ht.pair hp).sum ((ht.pair hc).sum hh))).shrink
  intro i j h
  rcases j with ⟨r,x,y⟩|⟨s,x,y⟩|⟨s,x,y,v,n⟩|L
  · exact ⟨h,trivial,trivial⟩
  · exact ⟨h,trivial,trivial⟩
  · change good (M i) s ∧ _ at h
    exact ⟨h.1,trivial,trivial,trivial,h.2⟩
  exact h

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem Given.smallRecord (hg : Given m x g) (hm : Ready m x M)
    (f : ∀ i,T i → Pouch (D i)) (S : ∀ i,Finset (V i)) :
    Capped m x (fun i (p : Parcel.Prefix (g i) (f i) (S i)) => p.claims ⊆ M i) :=
  ((Capped.field hg.edges).pair hm.subsets).ofCode
    (f:=fun _ p => (p.material,p.claims)) (fun _ _ => rfl) (fun _ _ h => ⟨trivial,h⟩)

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem Given.smallFrame (hg : Given m x g) (hm : Ready m x M)
    (f : ∀ i,T i → Pouch (D i)) (S : ∀ i,Finset (V i))
    (hn : Small (fun i => m.size (x i)) num) :
    Capped m x (fun i (p : Frame (g i) (f i) (S i)) => Road.stable (M i) (num i) p) :=
  (hg.smallRecord hm f S).pair ((hg.smallJob hm).list hn)

theorem Meter.rate (hn : Meter m x num) (C : Dial) :
    Meter m x (fun i => Road.clock C (num i)) :=
  (((((Meter.fixed m x 2).mul hn).add (Meter.fixed _ _ 1)).mul
    (Meter.fixed _ _ (lengthBound C+2))).add (Meter.fixed _ _ 1)).add (Meter.fixed _ _ 1)

theorem Lane.walk (h : Lane m x g f Y U C)
    (hs : Ready m x S) (hm : Ready m x M)
    (hw : Ready m x A) (hb : Ready m x bag)
    (hz : ∀ i,(A i).claims ⊆ M i) (he : ∀ i,∀ a ∈ bag i,fits (M i) a)
    (hn : Meter m x num) :
    Ready m x (fun i => (Road.next (Y i) (U i) C)^[num i] (A i,bag i)) := by
  have hl := hb.lengthBound.add (hn.small.mul (Small.const _ (stepSize C)))
  apply (h.graph.smallFrame hm f S hl).cycle hn (hw.zip hb)
  · intro i t ht
    have hh : stable (M i) (bag i).length (A i,bag i) := ⟨hz i,le_rfl,he i⟩
    exact (hh.steps (Y i) (U i) C t).pad (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)
  exact fun r _ p _ => (h.via r).tick (hs.via r) p

theorem Lane.resolve (h : Lane m x g f Y U C)
    (hs : Ready m x S) (hm : Ready m x M)
    (hw : Ready m x A) (hb : Ready m x bag)
    (hz : ∀ i,(A i).claims ⊆ M i) (he : ∀ i,∀ a ∈ bag i,fits (M i) a)
    (hn : Meter m x num) (hr : ∀ i,Road.Runs (Y i) (U i) C (A i) (bag i) (A' i) (num i)) :
    Ready m x A' :=
  (h.walk hs hm hw hb hz he hn).proj1.change fun i => by rw [(hr i).finish le_rfl]

end Tempo
