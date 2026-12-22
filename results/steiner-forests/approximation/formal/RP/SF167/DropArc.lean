import RP.SF167.CostBook
namespace R67.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


abbrev Cut (Γ : Type) := List Γ × Γ × List Γ

def breaks : List Γ → List (Cut Γ)
  | [] => []
  | j::l => ([],j,l)::(breaks l).map (fun d => (j::d.1,d.2))

theorem size_breaks (l : List Γ) : (breaks l).length=l.length := by
  induction l <;> simp_all [breaks]

theorem from_break : (o,j,r') ∈ breaks l ↔ l=o ++ j::r' := by
  induction l generalizing o with
  | nil => simp [breaks]
  | cons i l ih =>
    cases o with
    | nil => simp [breaks,eq_comm]
    | cons a o =>
      simp only [breaks,List.mem_cons,Prod.mk.injEq,List.cons_ne_nil,false_and,
        false_or,List.mem_map,List.cons_append,List.cons.injEq]
      constructor
      · rintro ⟨⟨l',x,y⟩,hh,he⟩
        obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := by simpa using he
        exact ⟨rfl,(ih.mp hh)⟩
      rintro ⟨rfl,he⟩
      exact ⟨(o,j,r'),ih.mpr he,⟨rfl,rfl⟩,rfl⟩

def tags (d : Device V I Γ) (l : List Γ) := allKeys (l.map d.info)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
omit [QCode V] in
theorem fee_leg (d : Device V I Γ) (l : List Γ) (j : Γ) :
    d.fee (j::l) = (d.info j).price + d.fee l :=
  price_cons _ _

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
omit [QCode V] in
theorem fee_split (d : Device V I Γ) (o r' : List Γ) (j : Γ) :
    d.fee (o ++ j::r') = d.fee o + ((d.info j).price + d.fee r') := by
  rw [Device.fee,List.map_append,price_join,List.map_cons,price_cons];rfl

omit [Fintype V] [DecidableEq V] in
omit [QCode V] in
theorem tags_split (d : Device V I Γ) (o r' : List Γ) (j : Γ) :
    tags d (o ++ j::r') = tags d o ∪ ((d.info j).keys ∪ tags d r') := by
  rw [tags,List.map_append,keys_join,List.map_cons,allKeys];rfl

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
omit [QCode V] in
theorem path_tail (h : Path d x y (o ++ j::r')) :
    Path d (d.dst j) y r' := by
  induction o generalizing x with
  | nil => cases h with | leg _ h => exact h
  | cons _ _ ih => cases h with | leg _ h => exact ih h

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
omit [QCode V] in
theorem space_tail (h : Spaced b ((o ++ j::r').map d.info)) :
    Spaced b (r'.map d.info) := by
  apply Spaced.tail (l:=(o ++ [j]).map d.info)
  simpa [List.map_append] using h

def qualifies (d : Device V I Γ) (u : I → ℚ) (b : ℚ)
    (P : Prefix g a H) (x : V) (l : List Γ) (cut : Cut Γ × V) :=
  let z := d.dst cut.1.2.1
  let R := via P x cut.2 z
  Net.Band.Desk.can g R.material x z ∧ Net.Band.Desk.can g R.material x cut.2 ∧
  charge u P R + bonus R z (tags d cut.1.2.2) b ≤
    d.fee cut.1.1 + (d.info cut.1.2.1).price + bonus P x (tags d l) b + 4*b*joinsPaid P R

instance qualified (d : Device V I Γ) (u : I → ℚ) (b : ℚ)
    (P : Prefix g a H) (x : V) (l : List Γ) (cut : Cut Γ × V) :
    Decidable (qualifies d u b P x l cut) := by unfold qualifies;infer_instance

def shortcuts (d : Device V I Γ) (u : I → ℚ) (b : ℚ)
    (P : Prefix g a H) (x : V) (l : List Γ) :=
  (breaks l ×ˢ (univ : Finset V).serial).filter fun j => decide (qualifies d u b P x l j)

theorem shortcut_count (d : Device V I Γ) (u : I → ℚ) (b : ℚ)
    (P : Prefix g a H) (x : V) (l : List Γ) :
    (shortcuts d u b P x l).length ≤ l.length * Fintype.card V := by
  unfold shortcuts
  apply (List.length_filter_le _ _).trans
  rw [List.length_product,size_breaks,length_serial,card_univ]

theorem in_shortcuts :
    ((o,j,r'),v) ∈ shortcuts d u b P x l ↔ l=o ++ j::r' ∧
      qualifies d u b P x l ((o,j,r'),v) := by
  simp only [shortcuts,List.mem_filter,List.mem_product,from_break,
    mem_serial,mem_univ,and_true,decide_eq_true_eq]
theorem through_pivot (hc : ((o,j,r'),v) ∈ shortcuts d u b P x l) :
    let Q := via P x v (d.dst j)
    g.walk Q.material x v ∧ g.walk Q.material v (d.dst j) := by
  have h1 := (Net.Band.Desk.can_test _ _ _ _).mp (in_shortcuts.mp hc).2.1
  have h2 := (Net.Band.Desk.can_test _ _ _ _).mp (in_shortcuts.mp hc).2.2.1
  exact ⟨h2,g.walk_trans (g.walk_symm h2) h1⟩

end
end R67.Parcel.Dispatch
