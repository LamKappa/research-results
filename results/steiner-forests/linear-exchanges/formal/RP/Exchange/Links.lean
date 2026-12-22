import RP.Exchange.Distance
/-! Additional abstract links. Internal meeting points are available to
other links only when marked in this augmented graph. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq E] [DecidableEq V]
  (g : Research.PhysicalGraph V E) (c : E → ℕ)
  (W : Finset E) (L : Finset (V × V))

def augmented : Research.PhysicalGraph V (E ⊕ (V × V)) :=
  ⟨Sum.elim g.ends id⟩
def granted : Research.EdgeSet (E ⊕ (V × V)) := Sum.elim (onSet W) (onSet L)
def abstractOK (D : V → V → Prop) := (augmented g).Feasible (granted W L) D
def realizes (S : Finset E) :=
  W ⊆ S ∧ ∀ p ∈ L, g.Reach (onSet S) p.1 p.2

theorem restore {D : V → V → Prop} {S : Finset E} (h : abstractOK g W L D)
    (hp : realizes g W L S) : g.Feasible (onSet S) D := by
  have hh : ∀ x y, (augmented g).Reach (granted W L) x y → g.Reach (onSet S) x y := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | @snoc a b _ he ih =>
      obtain ⟨e,ht,heq⟩ := he
      cases e with
      | inl e => exact ih.snoc ⟨_,is_on.mpr (hp.1 (is_on.mp ht)),heq⟩
      | inr p =>
        apply Research.PhysicalGraph.Reach.trans _ ih
        change p = (a,b) ∨ p = (b,a) at heq
        rcases heq with rfl|rfl
        · exact hp.2 _ (is_on.mp ht)
        exact backwards _ (hp.2 _ (is_on.mp ht))
  exact fun _ _ hd => hh _ _ (h hd)

def listCost := amount c W + ∑ p ∈ L, distance g c p

variable {g c} {B : ℕ}
def Bounded.material (h : Bounded g c B) (W : Finset E) (L : Finset (V × V)) :=
  W ∪ L.biUnion h.path

namespace Bounded
omit [DecidableEq V] in
theorem access (h : Bounded g c B) : realizes g W L (h.material W L) := by
  refine ⟨subset_union_left,fun p hp => larger _ ?_ (h.routes p).1⟩
  intro e he
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,he⟩)

omit [DecidableEq V] in
theorem actual (h : Bounded g c B) : amount c (h.material W L) ≤ listCost g c W L :=
  (amount_union ..).trans (Nat.add_le_add_left ((amount_many c h.path L).trans
    (sum_le_sum (fun p _ => (h.routes p).2))) _)

omit [DecidableEq E] [DecidableEq V] in
theorem capCost (h : Bounded g c B) :
    listCost g c W L ≤ amount c W + L.card*B := by
  unfold listCost
  have hh := sum_le_sum (s:=L) (fun p _ => h.bound p)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at hh
  exact Nat.add_le_add_left hh _

omit [DecidableEq V] in
theorem switch (h : Bounded g c B) (S : Finset E) (hs : realizes g W L S) :
    ∃ U : Finset E, realizes g W L U ∧ amount c U ≤ amount c S ∧
      amount c U ≤ amount c W + L.card*B := by
  by_cases ht : amount c S ≤ amount c W + L.card*B
  · exact ⟨S,hs,le_rfl,ht⟩
  have hu := (h.actual W L).trans (h.capCost W L)
  exact ⟨_,h.access W L,hu.trans (le_of_not_ge ht),hu⟩
end Bounded

variable {d b n m s : ℕ} {ε : ℝ} {G : Diagram d b n}
abbrev Retained (R : Finset (Old d b n)) := tagSet R ∅

def metricBill (m : ℕ) (G : Diagram d b n) (R : Finset (Old d b n))
    (K : Finset (Vertex d b n × Vertex d b n)) :=
  listCost G.graph (price m) (Retained R) K

theorem add_cost {R : Finset (Old d b n)} {S : Finset (Edge d b n)}
    (hs : Retained R ⊆ S) :
    amount (price m) (Retained R) + (edgeList S).card * (m+1) ≤ amount (price m) S := by
  have eq : edgeList (S \ Retained R) = edgeList S := by
    ext x
    simp [Retained,tagSet]
  have h := cost_new m (S \ Retained R)
  rw [eq] at h
  apply (Nat.add_le_add_left h _).trans_eq
  exact (Nat.add_comm ..).trans (sum_sdiff hs)

theorem physical_read {S : Finset (Edge d b n)} :
    ∃ R, onSet S = kept R (edgeList S) := by
  obtain ⟨R,A,he⟩ := from_edges (onSet S)
  have he' : tagSet R A = S := by rw [tagSet,he,listed_on]
  have hr : edgeList S = A := by rw [← he',new_held]
  exact ⟨R,hr.symm ▸ he.symm⟩

namespace Family
variable (w : Family ε m s G) {D : Needs d b n} (hD : Admissible G D)
  {R : Finset (Old d b n)} {K : Finset (Vertex d b n × Vertex d b n)}
  (ok : abstractOK G.graph (Retained R) K D)
include w hD ok
theorem short_physical {S : Finset (Edge d b n)}
    (hs : realizes G.graph (Retained R) K S)
    (hc : amount (price m) S < fee m (∅ : Finset (Old d b n)) ∅) :
    s < lengthCap n * K.card ∧
      Fintype.card (Vertex d b n) < factor m d * lengthCap n * K.card := by
  let hb := G.cap m (by have := w.large; omega)
  obtain ⟨U,hu,hc',hsp⟩ := hb.switch _ _ _ hs
  have ha := add_cost (m:=m) hu.1
  have hn : (edgeList U).card ≤ lengthCap n*K.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m+1 by omega)
    unfold diameter at hsp
    rw [mul_comm (lengthCap n),mul_assoc K.card]
    exact Nat.le_of_add_le_add_left (ha.trans hsp)
  obtain ⟨X,hx⟩ := physical_read (S:=U)
  have hf := restore _ _ _ ok hu
  rw [hx] at hf
  have h₀ : fee m X (edgeList U) < fee m (∅ : Finset (Old d b n)) ∅ := by
    rw [fee,← hx,quoted]
    exact hc'.trans_lt hc
  have hi := w.strict hD _ _ hf h₀
  have he : (G.hubs (edgeList U)).card ≤ lengthCap n*K.card := card_image_le.trans hn
  rw [mul_assoc]
  exact ⟨hi.1.trans_le he,hi.2.trans_le (Nat.mul_le_mul_left _ he)⟩

theorem short_metric (hc : metricBill m G R K < fee m (∅ : Finset (Old d b n)) ∅) :
    s < lengthCap n * K.card ∧
      Fintype.card (Vertex d b n) < factor m d * lengthCap n * K.card := by
  let hb := G.cap m (by have := w.large;omega)
  exact w.short_physical hD ok (hb.access _ _) ((hb.actual ..).trans_lt hc)
end Family

end
end Exchange
