import RP.SF167.ShipAlert
namespace R67.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [QCode I] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m : Bucket.Dial} {n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}

open Bucket Net
variable {y₀ : I → ℚ} {j₀ : I → ℕ} {ls : List (Finset (Spec V I))}


structure Deck (g : Net V E D) (a : I → Pouch D) where
  cost : V → V → ℚ
  dispatch : Router g a
  boards : List (Finset (Spec V I))
  first : Option (Cargo E I)

variable {w₀ : Deck g a}

structure Exact (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial)
    (L : Finset I) (w : Deck g a) : Prop where
  clean : w.first=none → Nonempty (Sketch g a y₀ u m L w.cost) ∧
    Delivers g a L u (top m y₀ L) w.cost (overhead m L) w.dispatch
  trigger : ∀ d, w.first=some d → AlertOK g a u L m w.boards d

def start (g : Net V E D) (a : I → Pouch D) : Deck g a :=
  ⟨direct g,immediate g a,[],none⟩

omit [QCode V] [QCode I] in
theorem start_ok (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial) :
    Exact g a y₀ u m ∅ (start g a) := by
  refine ⟨fun _ => ⟨⟨origin g a y₀ u m⟩,?_⟩,by simp [start]⟩
  rw [show top m y₀ ∅=0 by simp [top,peak],show overhead m (∅ : Finset I)=0 by simp [overhead]]
  exact start_here g a u

instance negativeDec (u : I → ℚ) (j : Spec V I) : Decidable (negative u j) := by
  unfold negative;infer_instance

def failing (u : I → ℚ) (U : Finset (Spec V I)) :=
  (U.filter (negative u)).serial.head?

def spot (y₀ u : I → ℚ) (m : Dial) (L S : Finset I) (w : Deck g a) :=
  let B := primitive g a y₀ m L S w.cost
  match w.first with
  | some x => some x
  | none => (failing u B).map (alert w.cost y₀ m L S w.dispatch)

def add (y₀ u : I → ℚ) (m : Dial) (L S : Finset I) (w : Deck g a) : Deck g a :=
  let values := Net.Band.Desk.buffer univ.serial (nextQuote g a L S w.cost y₀ u m)
  { cost := Net.Band.Desk.fetch 0 values
    dispatch := routeUp L S w.cost y₀ u m w.dispatch
    boards := primitive g a y₀ m L S w.cost :: w.boards
    first := spot y₀ u m L S w }

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem no_failure {U : Finset (Spec V I)} (h : failing u U = none) :
    ∀ j ∈ U, ¬negative u j := by
  intro j hj h'
  have he := mem_serial.mpr (show j ∈ U.filter (negative u) from mem_filter.mpr ⟨hj,h'⟩)
  rw [List.head?_eq_none_iff.mp h] at he
  contradiction

theorem Exact.append (h0 : Exact g a y₀ u m L w₀)
    (hs : Stride m y₀ L S) (hn : S.Nonempty) :
    Exact g a y₀ u m (L ∪ S) (add y₀ u m L S w₀) := by
  let U := primitive g a y₀ m L S w₀.cost
  have h1 := nextQuote_eq g a w₀.cost u hs hn
  constructor
  · intro he
    change spot y₀ u m L S w₀=none at he
    rw [spot] at he
    cases hx : w₀.first with
    | some d => rw [hx] at he;contradiction
    | none =>
      rw [hx] at he
      have h2 := no_failure (U:=U) (u:=u) (Option.map_eq_none_iff.mp he)
      obtain ⟨hc,hd⟩ := h0.clean hx
      refine ⟨?_,?_⟩
      case refine_2 =>
        dsimp only [add]
        rw [Net.Band.Desk.fetch_buffer (by simp)]
        exact up_ok hd hs hn h2
      dsimp only [add]
      rw [Net.Band.Desk.fetch_buffer (by simp),h1]
      exact hc.some.extend hs hn h2
  · intro d he
    change spot y₀ u m L S w₀=some d at he
    rw [spot] at he
    cases hx : w₀.first with
    | some r =>
      rw [hx] at he
      obtain rfl := Option.some.inj he
      exact (h0.trigger _ hx).inherit U subset_union_left
    | none =>
      rw [hx] at he
      obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp he
      have hj' : j ∈ U.filter (negative u) := by
        apply mem_serial.mp
        exact List.mem_of_mem_head? (show j ∈ failing u U by rw [show failing u U=_ from hj];simp)
      obtain ⟨hu,hneg⟩ := mem_filter.mp hj'
      exact alert_ok (h0.clean hx).2 hs.dist.1 hu hneg w₀.boards
end
end R67.Parcel.Dispatch
