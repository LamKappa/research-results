import DD.Scale.Walk

/-! A common finite catalog for every band. Rows with a physical ID
are parallel copies of the same edge, projected by union. A row with
no ID is either an identification inside a class or a priced spoke. -/
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]
abbrev Edge (V E : Type) := Option E × Bool × V

def original (r : V) (e : E) : Edge V E := (some e,false,r)
def pin (v : V) : Edge V E := (none,false,v)
def spoke (v : V) : Edge V E := (none,true,v)

def augment (G : Network V E) (f : V → V) (r : V) : Network V (Edge V E) :=
  ⟨fun a => match a.1 with
    | some e => G.ends e
    | none => (a.2.2, if a.2.1 then r else f a.2.2)⟩

def charge (w : E → ℚ) (b : ℚ) (i : Edge V E) :=
  match i.1 with
  | some e => w e
  | none => if i.2.1 then b else 0

def catalog (vs : List V) (es : List E) : List (Edge V E) :=
  (none :: es.map some).product ([false,true].product vs)

def unpack (i : Edge V E) : Finset E := match i.1 with | some e => {e} | none => ∅
def tip (i : Edge V E) : Finset V := match i.1 with
  | some _ => ∅
  | none => if i.2.1 then {i.2.2} else ∅
def projection (A : Finset (Edge V E)) := A.biUnion unpack
def heads (A : Finset (Edge V E)) := A.biUnion tip
def record (P : Finset E) (U M : Finset V) (r : V) :=
  (P.image (original r) ∪ U.image pin) ∪ M.image spoke

variable {w : E → ℚ} {P Q : Finset E} {U M : Finset V}
    {r : V} {b : ℚ} {vs : List V} {es : List E}

omit [DecidableEq V] [DecidableEq E] in
theorem available (v : ∀ i, i ∈ vs) (e : ∀ i, i ∈ es) :
    ∀ i, i ∈ catalog vs es := by
  rintro ⟨k,t,x⟩
  cases k <;> cases t <;> simp [catalog,v,e]

omit [DecidableEq V] [DecidableEq E] in
theorem charges (hc : ∀ i, 0 ≤ w i) (bn : 0 ≤ b) : ∀ i : Edge V E, 0 ≤ charge w b i := by
  rintro ⟨k,t,x⟩;cases k <;> cases t <;> simp [charge,hc,bn]

omit [DecidableEq V] [DecidableEq E] in
theorem price_one (w : E → ℚ) (b : ℚ) (i : Edge V E) :
    bill (fee w) (unpack i) + (tip i).card * (b:ℝ) = fee (charge w b) i := by
  rcases i with ⟨e,q,v⟩
  cases e <;> cases q <;> simp [unpack,tip,fee,charge,bill]

theorem read_bill (hc : ∀ i, 0 ≤ w i) (bn : 0 ≤ b) (A : Finset (Edge V E)) :
    bill (fee w) (projection A) + (heads A).card * (b:ℝ) ≤
      bill (fee (charge w b)) A := by
  induction A using Finset.induction_on with
  | empty => simp [projection,heads,bill]
  | @insert i A h ih =>
    have l := bill_union_le (fee w) (unpack i) (projection A) (nn hc)
    have m : ((tip i ∪ heads A).card:ℝ) ≤ (tip i).card + ((heads A).card:ℝ) := by
      exact_mod_cast card_union_le _ _
    have z := mul_le_mul_of_nonneg_right m (by exact_mod_cast bn : 0 ≤ (b:ℝ))
    have eq : bill (fee (charge w b)) (insert i A) = fee (charge w b) i + bill (fee (charge w b)) A :=
      sum_insert h
    rw [eq,projection,heads,biUnion_insert,biUnion_insert]
    unfold projection heads at ih
    rw [projection] at l
    rw [heads] at z
    linarith only [ih,z,l,price_one w b i]

theorem bill_images {D I : Type} [DecidableEq D] (F : Finset I) (u : I → D)
    (r : D → ℝ) (e : ∀ i, 0 ≤ r i) :
    bill r (F.image u) ≤ ∑ x ∈ F, r (u x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [bill]
  | @insert i F n ih =>
    rw [image_insert,sum_insert n]
    exact (insertion e _ _).trans (add_le_add le_rfl ih)

theorem upper_bill (hc : ∀ i, 0 ≤ w i) (bn : 0 ≤ b) (P : Finset E)
    (U M : Finset V) (r : V) :
    bill (fee (charge w b)) (record P U M r) ≤ bill (fee w) P + M.card * (b:ℝ) := by
  let c : Edge V E → ℝ := fee (charge w b)
  have p : ∀ i, 0 ≤ c i := nn (charges hc bn)
  have l := bill_images P (original r) c p
  have y : bill c (U.image pin) ≤ 0 := by
    simpa [pin,c,charge,fee] using bill_images U pin c p
  have m : bill c (M.image spoke) ≤ M.card*(b:ℝ) := by
    simpa [spoke,c,charge,fee] using bill_images M spoke c p
  refine (bill_union_le _ _ _ p).trans (add_le_add ?_ m)
  exact (bill_union_le _ _ _ p).trans (by linarith only [y,
    (show bill c (P.image (original r)) ≤ bill (fee w) P from l)])

end
end DD.Scale
