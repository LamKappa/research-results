import RP.SF167.TimeKeys
namespace Tempo.Road
open R67 R67.Net R67.Net.Band R67.Parcel R67.Parcel.Bucket R67.Parcel.Dispatch Finset
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Pouch D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical

abbrev Boxes (T : Type) := List (Finset T × Finset T)

variable {bs : Boxes T} {z : Finset T × Finset T}


def layer (C : Dial) (Y : T → ℚ) (S : Finset T) :=
  (below C Y S,S \ below C Y S)

def lineup (C : Dial) (Y : T → ℚ) (n : ℕ) (S : Finset T) : Boxes T :=
  ((trail (below C Y) n S).filter (fun s => decide (s≠∅))).map (layer C Y)

def Inside (X : Finset T) (bs : Boxes T) : Prop :=
  ∀ z ∈ bs,z.1 ⊆ X ∧ z.2 ⊆ X

omit [DecidableEq T] [QCode T] in
theorem Inside.rest {bs' : Boxes T} (h : Inside X bs) (he : bs' ⊆ bs) :
    Inside X bs' := fun _ ha => h _ (he ha)

omit [DecidableEq T] [QCode T] in
theorem Inside.shift (h : Inside X (z::bs)) : Inside X bs :=
  h.rest (List.tail_subset (z::bs))

omit [QCode T] in
theorem aligned (C : Dial) (Y : T → ℚ) (n : ℕ) (S : Finset T) :
    (lineup C Y n S).length ≤ n ∧ Inside S (lineup C Y n S) := by
  constructor
  · rw [lineup,List.length_map]
    exact (List.length_filter_le ..).trans (trail_length ..).le
  intro z hz
  obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hz
  have hh : A ⊆ S := (trail_closed (p:=fun t => t ⊆ S) (f:=below C Y) Subset.rfl
    (fun _ h => (lower_subset ..).trans h) n).2 _ (List.mem_filter.mp ha).1
  exact ⟨(lower_subset ..).trans hh,Subset.trans sdiff_subset hh⟩

omit [QCode T] in
theorem at_empty (C : Dial) (Y : T → ℚ) (n : ℕ) :
    lineup C Y n ∅=[] := by
  have hz : below C Y ∅=∅ := subset_empty.mp (lower_subset ..)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lineup,trail,List.filter_cons,hz]
    simpa only [lineup,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false] using ih

def layers (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial) (bs : Boxes T) :=
  bs.foldr (fun z => Dispatch.add Y U C z.1 z.2) (start g f)

theorem compute_eq (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ)
    (C : Dial) (n : ℕ) (S : Finset T) :
    compute g f Y U C n S=layers g f Y U C (lineup C Y n S) := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [compute]
    split
    next h => rw [h,at_empty]; rfl
    next h =>
      have hs : lineup C Y (n+1) S = layer C Y S :: lineup C Y n (below C Y S) := by
        rw [lineup,trail,List.filter_cons,ite_eq_left (decide_eq_true h),List.map_cons];rfl
      dsimp only
      rw [hs,ih];rfl

def rollPrice (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (z : Finset T × Finset T) (q : V → V → ℚ) :=
  nextQuote g f z.1 z.2 q Y U C
def quotes (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial) (bs : Boxes T) :=
  bs.foldr (rollPrice g f Y U C) (Parcel.direct g)

theorem fees_layers (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (bs : Boxes T) :
    (layers g f Y U C bs).cost = quotes g f Y U C bs := by
  induction bs with
  | nil => rfl
  | cons z l ih =>
    change (Dispatch.add _ _ _ _ _ (layers g f Y U C l)).cost=
      nextQuote g f z.1 z.2 (quotes g f Y U C l) Y U C
    simp only [Dispatch.add]
    rw [Desk.fetch_buffer (by simp),ih]

theorem Inputs.running (h : Inputs d m g C Y U X) (f : T → Pouch D)
    (he : Inside X bs) (x y : V) :
    (d.grow (bs.length*sweepCost C X.card)).accepts m (quotes g f Y U C bs x y) := by
  induction bs generalizing x y with
  | nil => exact (h.direct _ _).raise _
  | cons z bs ih =>
    have hh := he z List.mem_cons_self
    have ht := (h.lift (bs.length*sweepCost C X.card)).step
      hh.1 hh.2 (ih he.shift) (f:=f) x y
    exact ht.exportTo (by rw [List.length_cons,Nat.succ_mul])

end
end Tempo.Road
