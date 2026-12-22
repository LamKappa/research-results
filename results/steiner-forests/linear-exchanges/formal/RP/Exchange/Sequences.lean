import RP.Exchange.Links
namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {d b n m s : ℕ} {ε : ℝ} {G : Diagram d b n}

theorem changed_spokes (hb : Bounded G.graph (price m) (diameter m n))
    (R R' : Finset (Old d b n)) (L L' : Finset (Vertex d b n × Vertex d b n)) :
    (edgeList (hb.material (Retained R') L') \ edgeList (hb.material (Retained R) L)).card ≤
      lengthCap n*(L' \ L).card := by
  let W := (L' \ L).biUnion hb.path
  have hh : edgeList (hb.material (Retained R') L') \ edgeList (hb.material (Retained R) L) ⊆
      edgeList W := by
    intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    have h₁ := new_part.mp ha
    obtain h|h := mem_union.mp h₁
    · simp [Retained,tagSet] at h
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp h
    have hs : p ∉ L := fun hl => hn (new_part.mpr (mem_union_right _
      (mem_biUnion.mpr ⟨p,hl,he⟩)))
    exact new_part.mpr (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,hs⟩,he⟩)
  apply (card_le_card hh).trans
  have hu : ∀ p, amount (price m) (hb.path p) ≤ diameter m n := fun p =>
    (hb.routes p).2.trans (hb.bound p)
  have hc := (cost_new m W).trans ((amount_many (price m) hb.path (L' \ L)).trans
    (sum_le_sum fun i _ => hu i))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,diameter,← mul_assoc,mul_comm _ (lengthCap n)] at hc
  exact Nat.le_of_mul_le_mul_right hc (by omega)

def MetricBarrier (m s : ℕ) (G : Diagram d b n) (D : Needs d b n) :=
  ∀ (R : ℕ → Finset (Old d b n)) (K : ℕ → Finset (Vertex d b n × Vertex d b n)) (k : ℕ),
    R 0 = ∅ → K 0 = ∅ → (∀ i ≤ k, abstractOK G.graph (Retained (R i)) (K i) D) →
    (∀ i < k, 4*(lengthCap n*(K (i+1) \ K i).card) ≤ s) →
    metricBill m G (R k) (K k) < fee m (∅ : Finset (Old d b n)) ∅ →
    ∃ i ≤ k, 8*fee m (∅ : Finset (Old d b n)) ∅ + s ≤ 8*metricBill m G (R i) (K i)

theorem Family.metric_barrier (w : Family ε m s G) {D} (hd : Admissible G D) :
    MetricBarrier m s G D := by
  intro R K k _ hk hf hstep hlow
  let hb := G.cap m (by have := w.large;omega)
  let S := fun j => hb.material (Retained (R j)) (K j)
  let A := fun j => edgeList (S j)
  have hs (j : ℕ) : ∃ X, onSet (S j) = kept X (A j) := physical_read
  let X := fun j => (hs j).choose
  have hu (j : ℕ) : fee m (X j) (A j) ≤ metricBill m G (R j) (K j) := by
    change bill m (kept (hs j).choose (A j)) ≤ _
    rw [← (hs j).choose_spec,quoted]
    exact hb.actual ..
  have hp : ∀ j ≤ k, G.graph.Feasible (kept (X j) (A j)) D := by
    intro j hj
    change G.graph.Feasible (kept (hs j).choose (A j)) D
    rw [← (hs j).choose_spec]
    exact restore _ _ _ (hf j hj) (hb.access ..)
  have he := (w.strict hd _ _ (hp k le_rfl) ((hu k).trans_lt hlow)).1.trans_le card_image_le
  have ha : (A 0).card = 0 := by simp [A,S,Bounded.material,hk,Retained]
  have hinc : ∀ j < k, 4*(A (j+1)).card ≤ 4*(A j).card+s := by
    intro j hj
    have hl : A (j+1) ⊆ A j ∪ (A (j+1) \ A j) := by
      intro x hx
      by_cases h : x ∈ A j
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
    have := (card_le_card hl).trans (card_union_le ..)
    have hi : 4*(A (j+1) \ A j).card ≤ s :=
      (Nat.mul_le_mul_left 4 (changed_spokes hb (R j) (R (j+1)) (K j) (K (j+1)))).trans (hstep j hj)
    omega
  obtain ⟨i,hi,h₁,h₂⟩ := crossing (fun j => (A j).card) w.size ha he hinc
  have := w.pointwise hd _ _ (hp i hi) (card_image_le.trans h₂)
  have := hu i
  exact ⟨i,hi,by omega⟩

structure Metric (m s W : ℕ) (G : Diagram d b n) : Prop where
  metric : (∀ x y, distance G.graph (price m) (x,y) = 0 ↔ x=y) ∧
    (∀ x y, distance G.graph (price m) (x,y) = distance G.graph (price m) (y,x)) ∧
    ∀ x y z, distance G.graph (price m) (x,z) ≤
      distance G.graph (price m) (x,y) + distance G.graph (price m) (y,z)
  bounded : Bounded G.graph (price m) (diameter m n)
  original : ∀ e, distance G.graph (price m) (node e,parent e) = oldRate m e.2
  links : ∀ D, Admissible G D → ∀ R K, abstractOK G.graph (Retained R) K D →
    (metricBill m G R K < fee m (∅ : Finset (Old d b n)) ∅ ∨
     ∃ S, realizes G.graph (Retained R) K S ∧
       amount (price m) S < fee m (∅ : Finset (Old d b n)) ∅) →
      Fintype.card (Vertex d b n) < W*lengthCap n*K.card
  climb : ∀ D, Admissible G D → MetricBarrier m s G D

theorem Family.metric (w : Family ε m s G) : Metric m s (factor m d) G where
  metric := (G.cap m (by have := w.large;omega)).metric (positive m w.weight)
  bounded := G.cap m (by have := w.large;omega)
  original := G.no_discount m w.large
  links _ hD _ _ hok := by
    rintro (h|⟨S,hs,hc⟩)
    · exact (w.short_metric hD hok h).2
    exact (w.short_physical hD hok hs hc).2
  climb _ := w.metric_barrier

theorem metric_theorem (ε : ℝ) (hε : 0 < ε) :
    ∃ m d n W : ℕ, 0 < W ∧ ∀ s : ℕ, 0 < s →
      ∃ (b : ℕ) (g : Diagram d b n), Physical ε m s W g ∧ Metric m s W g := by
  obtain ⟨m,hm,he⟩ := parameters ε hε
  refine ⟨m,10*m,20*m-2,factor m (10*m), by unfold factor;omega,?_⟩
  intro s hs
  obtain ⟨b,g,hg⟩ := sizes (n:=20*m-2) hm he rfl (by omega) hs
  exact ⟨b,g,hg.physical,hg.metric⟩

end
end Exchange
