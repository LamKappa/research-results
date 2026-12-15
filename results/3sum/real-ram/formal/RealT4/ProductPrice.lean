import RealT4.PhysicalAP

/-! Lemma P with the original request count, including duplicates.
The base term pays for loading even when there is no request. -/
namespace RealT4.AP
open RealT4.Machine

def scaleCost (u x y q K : ℕ) := (1+(x+y)+K*q*slack q^5)*(u+1)^2

theorem priceProduct (u x y q K : ℕ) (hk : 0 < K) :
    footprint u x y q K ≤ 300032 * scaleCost u x y q K := by
  have eq : scaleCost u x y q K = work x y q K * (u+1)^2 := by
    unfold scaleCost work
    rw [Nat.add_assoc 1, Nat.add_comm 1]
  have hw := (work_parts x y q K hk).1.trans
    (Nat.le_mul_of_pos_right _ (show 0 < (u+1)^2 by positivity))
  rw [footprint, mainBound, Nat.mul_assoc, eq]
  omega

private theorem load_pos (H : Heap) (d : Data) : 1 ≤ (Phys.load H d).cost := by
  cases d <;> simp [Phys.load, Phys.pay, Phys.tipP, Phys.pairP, Phys.emit]

theorem product_pos {u K : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}
    (_s : RawOK u K X Y Q) {δ : ℝ} (_hδ : 0 < δ) :
    1 ≤ (Phys.start multiply ((u,K,δ),Q,Y,X)).cost :=
  (load_pos Heap.empty (pack ((u,K,δ),Q,Y,X))).trans (Nat.le_add_right _ _)

theorem product_spec (u K : ℕ) (X : List Left) (Y : List Right) (Q : List Ask) :
    (product u K X Y Q).length = Q.length ∧
    (∀ row ∈ product u K X Y Q, row.length = K) ∧
    ∀ i a : ℕ, ∀ hi : i < Q.length, a < K →
      ((product u K X Y Q)[i]?.bind (fun row => row[a]?)) = some (entry u X Y Q[i] a) := by
  refine ⟨List.length_map _, ?_, ?_⟩
  · intro row hr
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    simp
  · intro i a hi ha
    rw [product, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp [List.getElem?_map, List.getElem?_range ha]

end RealT4.AP
