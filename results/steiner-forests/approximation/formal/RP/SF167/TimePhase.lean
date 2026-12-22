import RP.SF167.TimeMeterStep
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


def listed (C : Dial) (Y : T → ℚ) (X : Finset T) (j : Bucket.key X) :=
  let R := names Y X (Dispatch.labels C Y X.card X) j
  lineup C Y R.card R

omit [QCode T] in
theorem listed_ok (C : Dial) (Y : T → ℚ) (X : Finset T) (j : Bucket.key X) :
    bounded X (listed C Y X j) := by
  let R := names Y X (Dispatch.labels C Y X.card X) j
  have h : R ⊆ X := filter_subset ..
  have hu := aligned C Y R.card R
  exact ⟨hu.1.trans (card_le_card h), fun t ht =>
    ⟨(hu.2 t ht).1.trans h,(hu.2 t ht).2.trans h⟩⟩

theorem listed_layers (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (X : Finset T) (j : Bucket.key X) :
    decks g f Y U C X j=layers g f Y U C (listed C Y X j) := by
  dsimp only [decks]
  rw [Desk.memo_at _ _ (mem_serial.mpr (mem_univ _)),compute_eq]
  rfl

def chosen (C : Dial) (Y : T → ℚ) (X : Finset T) (j : Option (Bucket.key X)) :=
  (j.map (listed C Y X)).getD []
omit [QCode T] in
theorem chosen_ok (C : Dial) (Y : T → ℚ) (X : Finset T) (j : Option (Bucket.key X)) :
    bounded X (chosen C Y X j) := by
  cases j with
  | none => exact ⟨Nat.zero_le _,fun _ h => nomatch h⟩
  | some _ => exact listed_ok ..

theorem chosen_fn (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (X : Finset T) (j : Option (Bucket.key X)) :
    how g f Y U C X j=runner g f Y U C (chosen C Y X j) := by
  cases j with
  | none => rfl
  | some j => rw [how,listed_layers];rfl

def permit (V : Type) [Fintype V] (C : Dial) (X : Finset T) :=
  1+overhead C X+overhead C X*((univ : Finset V).card+X.card)

omit [QCode V] [Fintype E] [QCode T] in
theorem allowed (A : Parcel.Prefix g f H) (X : Finset T) :
    potential A X ≤ (univ : Finset V).card+X.card :=
  Nat.add_le_add (card_image_le.trans (card_le_card (subset_univ H)))
    (card_le_card sdiff_subset)

theorem admits (hy : ∀ i ∈ X,0 < Y i) (hc : Clean g f Y U C X)
    (A : Parcel.Prefix g f H) (hA : A.claims ⊆ X)
    {v : V × V} (hv : g.walk univ v.1 v.2) :
    let e := depart (sendBy g f Y U C X) v A
    e.out.claims ⊆ X ∧ e.ticks ≤ permit V C X := by
  have hh := depart_ok (driver hy hc) A (pv:=v) hv
  exact ⟨hh.1.only.trans (union_subset hA Subset.rfl),
    (Nat.le_add_right ..).trans (hh.2.2.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (allowed A X)) _))⟩

def issue (C : Dial) (X : Finset T) := firstBudget C X*clock C X.card+lengthBound C+1

theorem ticket_runs {w : Marker V T}
    (hm : marker g f Y U C bs=some w) (hb : bounded X bs)
    (hk : (ticket g f Y U C w).ticks ≤ firstBudget C X) :
    let A := beginAt g f {w.2.1}
    let e := redeem g f Y U C w.1 w.2 {w.2.1} A
    (∀ j ∈ unpack g f Y U C w.1 w.2,fits X j) ∧
    Runs Y U C A (unpack g f Y U C w.1 w.2) e.out (issue C X) := by
  rw [ticket_eq] at hk
  obtain ⟨h1,h2,h3,h4,h5⟩ := marker_kept hm hb.2
  have hw : good X w.1 := ⟨⟨h1,h2⟩,h4.trans hb.1,h3⟩
  let A := beginAt g f {w.2.1}
  have ht := sized Y U C hw (A:=A) (empty_subset _) (j:=w.2) h5
  have he := Executes.redeem (s:=w.1) (executes g f Y U C h3) w.2 A
  exact ⟨ht.2.2,he.more (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _) _)⟩

end
end Tempo.Road
