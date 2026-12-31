import BOne.Symmetry

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 680000
namespace BOne.Single

open Word3
variable (x : Single) (y : Ram.Store)

def original (k : Fin x.len) := (Finset.univ ×ˢ Finset.univ).filter
  (fun ij : Fin x.len × Fin x.len =>
    x.val ij.1+x.val ij.2+x.val k=0 ∧ ij.1≠ij.2 ∧ ij.1≠k ∧ ij.2≠k)

def rows :=
  ∀ k : Fin x.len, y (4*k.val) = ((x.original k).card : ℤ) ∧
    y (4*k.val+1) = ∑ ij ∈ x.original k, x.f ij.1*x.g ij.2 ∧
    (y (4*k.val)=0 ↔ ¬ ∃ i j : Fin x.len,
      x.val i + x.val j + x.val k = 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
    (y (4*k.val)=0 → y (4*k.val+2)=0 ∧ y (4*k.val+3)=0) ∧
    (y (4*k.val)≠0 → ∃ i j : Fin x.len, x.val i + x.val j + x.val k = 0 ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ y (4*k.val+2)=(i.val:ℤ)+1 ∧ y (4*k.val+3)=(j.val:ℤ)+1)

def symmetries :=
  (∀ k : Fin x.len, y (4*k.val) = 2*((x.oriented k).card:ℤ)) ∧
  ((∀ i j, x.f i*x.g j = x.f j*x.g i) →
    ∀ k : Fin x.len, y (4*k.val+1)/2 = ∑ ij ∈ x.oriented k, x.f ij.1*x.g ij.2) ∧
  (∑ k : Fin x.len, y (4*k.val)) = 6*(x.sorted.card:ℤ)

theorem read_rows (h : x.answers y) : x.rows y := by
  intro k
  have c : x.pairs k=x.original k := x.pairs_eq k
  have hc : (x.original k).card=(x.triples k).length := by
    rw [←c,pairs,List.toFinset_card_of_nodup (x.nodup k)]
  have he : y (4*k.val)=0 ↔ x.triples k=[] := by rw [(h k).1];simp
  refine ⟨by rw [hc];exact (h k).1,?_,?_,?_,?_⟩
  · rw [←c,(h k).2.1,←x.weights];rfl
  · rw [he]
    constructor
    · rintro r ⟨i,j,hij⟩
      have hi := (x.mem_triples k i j).mpr hij
      simp [r] at hi
    intro h0
    cases e : x.triples k with
    | nil => rfl
    | cons ij xs =>
      exact (h0 ⟨ij.1,ij.2,(x.mem_triples k _ _).mp (by simp [e])⟩).elim
  · intro hz
    simpa only [he.mp hz,ite_true] using (h k).2.2
  intro hn
  have he' : x.triples k≠[] := fun h => hn (he.mpr h)
  have h1 := (h k).2.2
  rw [ite_eq_right he'] at h1
  obtain ⟨i,j,hij,h2,h3⟩ := h1
  obtain ⟨hs,hij,hik,hjk⟩ := (x.mem_triples k i j).mp hij
  exact ⟨i,j,hs,hij,hik,hjk,h2,h3⟩

theorem read_symmetries (h : x.answers y) : x.symmetries y := by
  refine ⟨?_,?_,?_⟩
  · intro k
    rw [(h k).1,x.two]
    push_cast
    rfl
  · intro hs k
    rw [(h k).2.1]
    exact x.half_weight k hs
  simp_rw [fun k => (h k).1]
  exact_mod_cast x.six

end BOne.Single
