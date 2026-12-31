import RP.SF167.TimeViews
import RP.SF167.ShipOutput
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

abbrev Stamp (T : Type) := (Finset T × Finset T) × Boxes T
abbrev Marker (V T : Type) := Stamp T × Spec V T
def checkStamp (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (t : Stamp T) : List (Marker V T) :=
  let q := quotes g f Y U C t.2
  ((failing U (primitive g f Y C t.1.1 t.1.2 q)).map (fun j => (t,j))).toList

def marker (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (bs : Boxes T) : Option (Marker V T) :=
  ((views bs).reverse.flatMap (checkStamp g f Y U C)).head?

def ticket (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (t : Marker V T) :=
  let w := layers g f Y U C t.1.2
  alert w.cost Y C t.1.1.1 t.1.1.2 w.dispatch t.2

theorem marker_step (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (z : Finset T × Finset T) (bs : Boxes T) :
    marker g f Y U C (z::bs) =
      match marker g f Y U C bs with
      | some j => some j
      | none => (failing U (primitive g f Y C z.1 z.2 (quotes g f Y U C bs))).map
          (fun j => ((z,bs),j)) := by
  unfold marker
  rw [through,List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]
  cases (views bs).reverse.flatMap (checkStamp g f Y U C) with
  | cons => rfl
  | nil =>
    dsimp only [checkStamp]
    cases failing U (primitive g f Y C z.1 z.2 (quotes g f Y U C bs)) <;> rfl

theorem marker_maps (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (bs : Boxes T) :
    (layers g f Y U C bs).first = (marker g f Y U C bs).map (ticket g f Y U C) := by
  induction bs with
  | nil => rfl
  | cons z bs ih =>
    change spot Y U C z.1 z.2 (layers g f Y U C bs)=_
    rw [spot,ih,marker_step]
    cases marker g f Y U C bs with
    | some => rfl
    | none =>
      rw [fees_layers]
      simp only [Option.map_none,Option.map_map,Function.comp_def,ticket,fees_layers]

theorem marker_kept {w : Marker V T} (e : marker g f Y U C bs=some w) (h : Inside X bs) :
    w.1.1.1 ⊆ X ∧ w.1.1.2 ⊆ X ∧ Inside X w.1.2 ∧ w.1.2.length ≤ bs.length ∧
      w.2.2.2.1 ⊆ X := by
  obtain ⟨⟨z,t⟩,hz,hj⟩ := List.mem_flatMap.mp (List.mem_of_mem_head? e)
  have hs : z::t <:+ bs := containsView (List.mem_reverse.mp hz)
  have hl := h.rest hs.subset
  have hh := hl _ List.mem_cons_self
  obtain ⟨j,he,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hj)
  have hm := (mem_filter.mp (mem_serial.mp (List.mem_of_mem_head? he))).1
  exact ⟨hh.1,hh.2,hl.shift,(Nat.le_succ _).trans hs.length_le,
    (in_pieces.mp hm).1.trans hh.2⟩
end
end Tempo.Road
