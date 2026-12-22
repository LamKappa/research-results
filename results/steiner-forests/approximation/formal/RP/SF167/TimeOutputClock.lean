import RP.SF167.TimePhase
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

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.overhead (hm : Ready m x M) (C : Dial) :
    Meter m x (fun i => Dispatch.overhead C (M i)) :=
  (Meter.fixed _ _ (Bucket.lengthBound C)).mul ((Meter.fixed _ _ 3).mul hm.amount)

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.issue (hm : Ready m x M) (C : Dial) :
    Meter m x (fun i => Road.issue C (M i)) :=
  let o := hm.overhead C
  let b := (Meter.fixed _ _ (Bucket.lengthBound C)).add (o.mul ((Meter.fixed _ _ 1).add hm.amount))
  ((b.mul (hm.amount.rate C)).add (Meter.fixed _ _ (Bucket.lengthBound C))).add (Meter.fixed _ _ 1)

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
omit [(i : I) → DecidableEq (T i)] in
theorem Given.permit (hg : Given m x g) (hm : Ready m x M) (C : Dial) :
    Meter m x (fun i => Road.permit (V i) C (M i)) :=
  let o := hm.overhead C
  ((Meter.fixed _ _ 1).add o).add (o.mul (hg.points.amount.add hm.amount))

omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.repin (hw : Ready m x A) (a : ∀ i,V i) :
    Ready m x (fun i => (A i).introduce (a i)) := hw

namespace Lane
variable (h : Lane m x g f Y U C) (hm : Ready m x M)
include h hm

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem lineup (hk : Ready m x keyOf) :
    Ready m x (fun i => listed C (Y i) (M i) (keyOf i)) :=
  (hm.names h.rates C hk).lineup h.rates C

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem chosen (ho : Ready m x opt) :
    Ready m x (fun i => Road.chosen C (Y i) (M i) (opt i)) :=
  (ho.mapOpt _ (fun r _ hk _ => (h.via r).lineup (hm.via r) hk)).fromOption (Ready.nil ..)

theorem runOnce (hs : Ready m x S) (hw : Ready m x A) (hz : ∀ i,(A i).claims ⊆ M i)
    (hbs : Ready m x bs) (hc : ∀ i,bounded (M i) (bs i))
    (ha : Ready m x a) (hb : Ready m x b) (hn : Meter m x num)
    (he : ∀ i,(mainJob (Y i) (U i) C (bs i) (a i) (b i) (A i)).ticks ≤ num i) :
    Ready m x (fun i => (mainJob (Y i) (U i) C (bs i) (a i) (b i) (A i)).out) := by
  refine h.resolve hs hm hw (hbs.send ha hb).unit hz ?_ (hn.mul (hm.amount.rate C)) ?_
  · intro i a ht
    rw [List.mem_singleton.mp ht];exact hc i
  intro i
  have e := executes (g i) (f i) (Y i) (U i) C (hc i).2 (a i) (b i) (A i)
  exact e.more (Nat.mul_le_mul_right _ (he i))

theorem departure (hs : Ready m x S) (hw : Ready m x A) (hz : ∀ i,(A i).claims ⊆ M i)
    (hv : Ready m x v) (hj : ∀ i,(g i).walk univ (v i).1 (v i).2)
    (hy : ∀ i,∀ t ∈ M i,0 < Y i t)
    (hc : ∀ i,Clean (g i) (f i) (Y i) (U i) C (M i)) :
    Ready m x (fun i => (depart (sendBy (g i) (f i) (Y i) (U i) C (M i)) (v i) (A i)).out) := by
  have ht := h.graph.favorite h.pouch h.rates h.prizes C hm hv
  have hr := h.chosen hm ht
  have he (i) := (admits (hy i) (hc i) (A i) (hz i) (v:=v i) (hj i)).2
  have hd (i) : depart (sendBy (g i) (f i) (Y i) (U i) C (M i)) (v i) (A i) =
      mainJob (Y i) (U i) C (Road.chosen C (Y i) (M i)
        (preferred (g i) (f i) (Y i) (U i) C (M i) (v i))) (v i).1 (v i).2
        ((A i).introduce (v i).1) := by rw [depart,sendBy,chosen_fn];rfl
  exact (h.runOnce hm (hv.proj1.insert hs) (hw.repin _) hz hr (fun _ => chosen_ok ..)
    hv.proj1 hv.proj2 (h.graph.permit hm C) (fun i => by rw [← hd];exact he i)).change
      fun i => by rw [hd]

end Lane
end Tempo
