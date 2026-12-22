import RP.SF167.TimeOutputClock
namespace Tempo.Road
open R67 R67.Net R67.Net.Band R67.Parcel R67.Parcel.Bucket R67.Parcel.Dispatch Finset
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Pouch D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical


variable {bs : Boxes T} {z : Finset T × Finset T}

variable {H : Finset V} {A A' : Parcel.Prefix g f H} {s : Stamp T}
    {a b v : V} {n N : ℕ} {l : List (V × V)}

variable {A'' : Parcel.Prefix g f H} {i : Job V T} {t r : List (Job V T)} {k h : ℕ}
open Function

variable {p : Frame g f H}


def delivery (e : Cargo E T) := (e.items,e.names)

theorem early {j : Bucket.key X} {w : Marker V T}
    (hy : ∀ i ∈ X, 0 < Y i)
    (he : marker g f Y U C (listed C Y X j)=some w) :
    (ticket g f Y U C w).ticks ≤ firstBudget C X := by
  have hm : (decks g f Y U C X j).first=some (ticket g f Y U C w) := by
    rw [listed_layers,marker_maps,he];rfl
  have ht := ((decks_ok g f U C hy j).trigger _ hm).2.2
  exact ht.trans (first_mono _ (filter_subset ..))

end
end Tempo.Road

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

theorem alertId (hm : Ready m x M) :
    Ready m x (fun i => alertIndex (g i) (f i) (Y i) (U i) C (M i)) :=
  h.graph.firstAlert h.pouch h.rates h.prizes C hm

theorem earlyTicket (hm : Ready m x M)
    {w : ∀ i,Marker (V i) (T i)} (hw : Ready m x w) (hc : ∀ i,bounded (M i) (bs i))
    (he : ∀ i,marker (g i) (f i) (Y i) (U i) C (bs i)=some (w i))
    (hk : ∀ i,(ticket (g i) (f i) (Y i) (U i) C (w i)).ticks ≤ firstBudget C (M i)) :
    Ready m x (fun i => delivery (ticket (g i) (f i) (Y i) (U i) C (w i))) := by
  let H := fun i => ({(w i).2.1} : Finset (V i))
  let R := fun i => redeem (g i) (f i) (Y i) (U i) C (w i).1 (w i).2 (H i)
    (beginAt (g i) (f i) (H i))
  have ht (i) := ticket_runs (he i) (hc i) (hk i)
  have hr : Ready m x (fun i => (R i).out) :=
    h.resolve hw.proj2.proj1.singleton hm (Ready.beginHere m x g f H)
      (h.unpack hw.proj1 hw.proj2) (fun _ => empty_subset _) (fun i => (ht i).1)
        (hm.issue C) (fun i => (ht i).2)
  exact hr.witness.change fun i => by rw [ticket_eq];rfl

theorem first (hm : Ready m x M) (hk : Ready m x keyOf)
    (hy : ∀ i,∀ t ∈ M i,0 < Y i t) :
    Ready m x (fun i =>
      (decks (g i) (f i) (Y i) (U i) C (M i) (keyOf i)).first.map Road.delivery) := by
  have ht := h.graph.mark h.pouch h.rates h.prizes C (h.lineup hm hk)
  have hu := ht.mapOpt (fun i t => delivery (ticket (g i) (f i) (Y i) (U i) C t))
    (fun r _ hw he => (h.via r).earlyTicket (hm.via r) hw
      (fun _ => listed_ok ..) he (fun i => early (hy _) (he i)))
  exact hu.change fun _ => by rw [listed_layers,marker_maps,Option.map_map];rfl

end Lane
end Tempo
