import RP.Exchange.Physical

/-! Metric lengths use walks, physical costs use unions of edge IDs. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq E]

def onSet (S : Finset E) : Research.EdgeSet E := fun e => decide (e ∈ S)
def listed [Fintype E] (P : Research.EdgeSet E) := univ.filter fun e => P e
omit [DecidableEq E] in
@[simp] theorem mem_listed [Fintype E] {P : Research.EdgeSet E} {e : E} :
    e ∈ listed P ↔ P e := by simp [listed]
@[simp] theorem on_listed [Fintype E] (P : Research.EdgeSet E) : onSet (listed P) = P := by
  funext e
  simp [onSet]
@[simp] theorem listed_on [Fintype E] (P : Finset E) : listed (onSet P) = P := by
  ext
  simp [onSet]
@[simp] theorem is_on {P : Finset E} {e : E} : onSet P e = true ↔ e ∈ P := decide_eq_true_iff

theorem larger (g : Research.PhysicalGraph V E) {S T : Finset E} {x y}
    (h : S ⊆ T) (hxy : g.Reach (onSet S) x y) : g.Reach (onSet T) x y := by
  induction hxy with
  | refl => exact .refl
  | snoc _ h0 ih =>
    obtain ⟨e,he,ha⟩ := h0
    exact ih.snoc ⟨e,is_on.mpr (h (is_on.mp he)),ha⟩

def amount (c : E → ℕ) (P : Finset E) := ∑ e ∈ P, c e
theorem amount_union (c : E → ℕ) (P Q : Finset E) :
    amount c (P ∪ Q) ≤ amount c P + amount c Q := by
  unfold amount
  exact (Nat.le_add_right _ _).trans_eq sum_union_inter
omit [DecidableEq E] in
theorem amount_le (c : E → ℕ) {S T : Finset E} (h : S ⊆ T) :
    amount c S ≤ amount c T := sum_le_sum_of_subset h
omit [DecidableEq E] in
theorem amount_one (c : E → ℕ) {e : E} {S : Finset E} (h : e ∈ S) :
    c e ≤ amount c S := single_le_sum (fun _ _ => Nat.zero_le _) h
theorem amount_many {I : Type} (c : E → ℕ) (B : I → Finset E) (A : Finset I) :
    amount c (A.biUnion B) ≤ ∑ i ∈ A, amount c (B i) := by
  induction A using Finset.induction_on with
  | empty => simp [amount]
  | @insert i A hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (amount_union ..).trans (Nat.add_le_add_left ih _)

variable (g : Research.PhysicalGraph V E) (c : E → ℕ)

/-- A walk with its exact additive length. -/
inductive Trip : V → V → ℕ → Prop
  | stay (x : V) : Trip x x 0
  | edge (e : E) : Trip (g.ends e).1 (g.ends e).2 (c e)
  | reverse {x y p} : Trip x y p → Trip y x p
  | join {x y z p q} : Trip x y p → Trip y z q → Trip x z (p+q)

omit [DecidableEq E] in
theorem backwards {P x y} (h : g.Reach P x y) : g.Reach P y x := by
  induction h with
  | refl => exact .refl
  | snoc _ hs ih => exact Research.PhysicalGraph.Reach.trans _ (.snoc .refl (g.adj_symm hs)) ih

theorem witness {x y : V} {p : ℕ} (h : Trip g c x y p) :
    ∃ P : Finset E, g.Reach (onSet P) x y ∧ amount c P ≤ p := by
  induction h with
  | stay => exact ⟨∅,.refl,le_rfl⟩
  | edge e =>
    exact ⟨{e},.snoc .refl ⟨e,is_on.mpr (mem_singleton_self _),.inl rfl⟩,by simp [amount]⟩
  | reverse _ ih =>
    obtain ⟨P,hP,hp⟩ := ih
    exact ⟨_,backwards g hP,hp⟩
  | join _ _ ih hk =>
    obtain ⟨P,hP,hp⟩ := ih
    obtain ⟨Q,hQ,hq⟩ := hk
    exact ⟨_,Research.PhysicalGraph.Reach.trans _
      (larger g (subset_union_left (s₂:=Q)) hP) (larger g subset_union_right hQ),
      (amount_union ..).trans (Nat.add_le_add hp hq)⟩

omit [DecidableEq E] in
/-- Positive weights make all nonconstant walks positive. -/
theorem zero_trip {x y p} (hc : ∀ e, 0 < c e) (h : Trip g c x y p) (hp : p = 0) : x = y := by
  induction h with
  | stay => rfl
  | edge e => exact ((hc e).ne' hp).elim
  | reverse _ ih => exact (ih hp).symm
  | join _ _ ih hi => exact (ih (by omega)).trans (hi (by omega))

variable {d b n : ℕ} (m : ℕ)
def tagSet (R : Finset (Old d b n)) (A : Finset (Leaf d b n)) :=
  listed (kept R A)

theorem paid_set (P : Research.EdgeSet (Edge d b n)) :
    amount (price m) (listed P) = bill m P := by rw [amount,listed,sum_filter];rfl

theorem quoted (P : Finset (Edge d b n)) : bill m (onSet P) = amount (price m) P := by
  rw [← paid_set,listed_on]

theorem physical_set (R : Finset (Old d b n)) (A : Finset (Leaf d b n)) :
    amount (price m) (tagSet R A) = fee m R A := paid_set ..

def edgeList (P : Finset (Edge d b n)) : Finset (Leaf d b n) :=
  univ.filter fun x => Sum.inr x ∈ P

@[simp] theorem new_part {x : Leaf d b n} {P : Finset (Edge d b n)} :
    x ∈ edgeList P ↔ Sum.inr x ∈ P := by simp [edgeList]

@[simp] theorem new_held (R : Finset (Old d b n)) (A : Finset (Leaf d b n)) :
    edgeList (tagSet R A) = A := by ext;simp [tagSet]

theorem cost_new (P : Finset (Edge d b n)) :
    (edgeList P).card * (m+1) ≤ amount (price m) P := by
  have h : (edgeList P).image (Sum.inr (α:=Old d b n)) ⊆ P := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact new_part.mp hx
  apply le_trans _ (amount_le (price m) h)
  unfold amount
  rw [sum_image (fun _ _ _ _ h' => Sum.inr.inj h')]
  simp [price]

end
end Exchange
