import DD.Scale.Pairs
import DD.Scale.Quotient

/-! Scan all short terminal pairs of one large class. A selected
connector is an actual shortest path at the original price and
strictly decreases the number of still disconnected terminal classes. -/
namespace DD.Scale
open KSum Physical Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Network V E) (w : E → ℚ) (vs : List V) (es : List E)
    (f : V → V) (r : V)

def path (z : V × V) : Finset E :=
  match Distance.shortest G es w z.1 z.2 with
  | none => ∅
  | some q => q.2.toFinset

def addLink (P : Finset E) (z : V × V) :=
  if colors G f r vs es P z.1 = colors G f r vs es P z.2 then P
  else P ∪ path G w es z

def stitch (P : Finset E) (L : List (V × V)) :=
  L.foldl (addLink G w vs es f r) P

variable {G w vs es f r} {U : List V} {b : ℚ}
  {P Q : Finset E} {z : V × V} {B : Finset V} {L : List (V × V)}

theorem path_ok (p : ∀ i, 0 ≤ w i) (h : check G w es b z.1 z.2) :
    Reach G (path G w es z) z.1 z.2 ∧ bill (fee w) (path G w es z) ≤ b := by
  obtain ⟨q,s,c⟩ := least p ((checked p b).mp h)
  rw [path,s]
  have r := Distance.shortest_sound p s
  exact ⟨r.1,r.2.trans c⟩

theorem adds_only (G : Network V E) (w : E → ℚ) (vs : List V) (es : List E)
    (f : V → V) (r : V) (P : Finset E) (z : V × V) :
    P ⊆ addLink G w vs es f r P z := by
  rw [addLink];split;exact Subset.refl _;exact subset_union_left

theorem stitch_sub (G : Network V E) (w : E → ℚ) (vs : List V) (es : List E)
    (f : V → V) (r : V) (P : Finset E) (L : List (V × V)) :
    P ⊆ stitch G w vs es f r P L := by
  induction L generalizing P with
  | nil => exact Subset.refl _
  | cons z L ih => exact (adds_only G w vs es f r P z).trans (ih _)

def potential (G : Network V E) (w : E → ℚ) (vs : List V) (es : List E)
    (f : V → V) (r : V) (B : Finset V) (b : ℚ) (P : Finset E) :=
  bill (fee w) P + (size B (colors G f r vs es P) : ℝ)*b

theorem paid_link (av : ∀ i, i ∈ es) (p : ∀ i, 0 ≤ w i) (bn : 0 ≤ b)
    (h : check G w es b z.1 z.2) (l : z.1 ∈ B) (u : z.2 ∈ B)
    (vs : List V) (f : V → V) (r : V) (P : Finset E) :
    let Q := addLink G w vs es f r P z
    colors G f r vs es Q z.1 = colors G f r vs es Q z.2 ∧
    potential G w vs es f r B b Q ≤ potential G w vs es f r B b P := by
  dsimp only [addLink];split
  · exact ⟨‹_›,le_rfl⟩
  rename_i e
  have a := path_ok p h
  let Q := P ∪ path G w es z
  have x : colors G f r vs es Q z.1 = colors G f r vs es Q z.2 :=
    embedded_eq f r vs av (reach_mono _ subset_union_right a.1)
  have cut := shrinks (no_increase G f r vs av subset_union_left B) l u e x
  have v : (size B (colors G f r vs es Q) : ℝ)+1 ≤ size B (colors G f r vs es P) := by
    exact_mod_cast Nat.succ_le_of_lt cut
  refine ⟨x,?_⟩
  have y := mul_le_mul_of_nonneg_right v (by exact_mod_cast bn : (0:ℝ) ≤ b)
  have k : bill (fee w) Q ≤ bill (fee w) P + b :=
    (bill_union_le _ _ _ (nn p)).trans (add_le_add le_rfl a.2)
  change potential G w vs es f r B b Q ≤ _
  rw [potential,potential]
  linarith only [k,y]

theorem stitched (av : ∀ i, i ∈ es) (p : ∀ i, 0 ≤ w i) (bn : 0 ≤ b)
    (h : ∀ z ∈ L, check G w es b z.1 z.2 ∧ z.1 ∈ B ∧ z.2 ∈ B)
    (vs : List V) (f : V → V) (r : V) (P : Finset E) :
    let Q := stitch G w vs es f r P L
    (∀ z ∈ L, colors G f r vs es Q z.1 = colors G f r vs es Q z.2) ∧
    potential G w vs es f r B b Q ≤ potential G w vs es f r B b P := by
  induction L generalizing P with
  | nil => exact ⟨by simp,le_rfl⟩
  | cons z L ih =>
    obtain ⟨g,x,y⟩ := h z (by simp)
    have e := paid_link av p bn g x y vs f r P
    have next := ih (fun _ u => h _ (List.mem_cons_of_mem _ u)) (addLink G w vs es f r P z)
    refine ⟨?_,next.2.trans e.2⟩
    intro q hq
    rcases List.mem_cons.mp hq with eq|mem
    · subst q
      exact no_increase G f r vs av (stitch_sub G w vs es f r _ L) B _ x _ y e.1
    · exact next.1 q mem
end
end DD.Scale
