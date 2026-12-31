import DD.Scale.Corridor
import DD.Scale.Capital

namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Network V E} {c : E → ℝ} {F H P : Finset E} {T B : Finset V}
  {a b p q d m : ℝ} {x y u v r : V} {f g j : V → V}

theorem account (s : Band G c H T f g a b) (k : F ⊆ H)
    (same : respects (bucket T g r) f j)
    (best : Cheapest G c F (bucket T g r) j x y d) (dt : d ≤ b)
    (walk : Trip G c F u v m P) (l : Close G c F x u p)
    (z : Close G c F v y q) (length : p+m+q = d) :
    P ⊆ slice G c F b (bucket T g r) ∧
      bill c (P ∩ pool G c F a T f) ≤ front a p m + front a q m := by
  induction walk generalizing q with
  | home =>
    refine ⟨empty_subset _,?_⟩
    rw [empty_inter,bill,sum_empty]
    exact add_nonneg (front0 le_rfl ..) (front0 le_rfl ..)
  | @last v t m Q e h me he ih =>
    have hop := Close.one me he c
    obtain ⟨prev,u⟩ := ih (hop.join z s.nn) (by linarith only [length])
    have start := l.join (h.usable s.nn) s.nn
    obtain ⟨add,lift⟩ := old_edge s k same best dt start me he z (by linarith only [length])
    refine ⟨insert_subset_iff.mpr ⟨add,prev⟩,?_⟩
    by_cases paid : e ∈ pool G c F a T f
    · have eq : insert e Q ∩ pool G c F a T f =
          insert e (Q ∩ pool G c F a T f) := by ext; simp;grind
      rw [eq]
      exact (insertion s.nn _ _).trans (patch (s.nn e) u (lift paid))
    · have eq : insert e Q ∩ pool G c F a T f = Q ∩ pool G c F a T f := by
        ext; simp;grind
      rw [eq]
      exact u.trans (add_le_add (front_mono (s.nn e) _ _) (back_mono (s.nn e) _ _))

def Usable (G : Network V E) (F : Finset E) (B : Finset V) (j : V → V)
    (v : V × V × Finset E) :=
  v.1 ∈ B ∧ v.2.1 ∈ B ∧ j v.1 ≠ j v.2.1 ∧ v.2.2 ⊆ F ∧ Reach G v.2.2 v.1 v.2.1

omit [DecidableEq V] in
theorem least_crossing (G : Network V E) (c : E → ℝ) (F : Finset E) {j : V → V}
    (h : ∃ x ∈ B, ∃ y ∈ B, j x ≠ j y ∧ Close G c F x y b) :
    ∃ x y d, Cheapest G c F B j x y d ∧ Close G c F x y d ∧ d ≤ b := by
  classical
  let S := (B ×ˢ (B ×ˢ F.powerset)).filter (Usable G F B j)
  have spec (x y : V) (P : Finset E) : (x,y,P) ∈ S ↔ Usable G F B j (x,y,P) := by
    refine ⟨fun h => (mem_filter.mp h).2,fun u => mem_filter.mpr ⟨?_,u⟩⟩
    exact mem_product.mpr ⟨u.1,mem_product.mpr ⟨u.2.1,mem_powerset.mpr u.2.2.2.1⟩⟩
  obtain ⟨x,m,y,n,d,P,u,p,v⟩ := h
  have init : (x,y,P) ∈ S := (spec ..).mpr ⟨m,n,d,u,p⟩
  obtain ⟨⟨a,z,Q⟩,f,min⟩ := exists_min_image S (fun t => bill c t.2.2) ⟨_,init⟩
  obtain ⟨l,r,e,k,g⟩ := (spec ..).mp f
  refine ⟨a,z,_,⟨l,r,e,?_⟩,⟨Q,k,g,le_rfl⟩,(min _ init).trans v⟩
  intro i mi j mj ne t ht
  obtain ⟨D,d,f,r⟩ := ht
  exact (min _ ((spec ..).mpr ⟨mi,mj,ne,d,f⟩)).trans r

theorem passage {w : E → ℚ} (s : Band G (fee w) H T f g a b) (k : F ⊆ H)
    (same : respects (bucket T g r) f j)
    (h : ∃ x ∈ bucket T g r, ∃ y ∈ bucket T g r, j x ≠ j y ∧ Close G (fee w) F x y b) :
    ∃ x ∈ bucket T g r, ∃ y ∈ bucket T g r, j x ≠ j y ∧ ∃ Q,
      Q ⊆ slice G (fee w) F b (bucket T g r) ∧ Reach G Q x y ∧
      bill (fee w) (Q ∩ pool G (fee w) F a T f) ≤ a := by
  obtain ⟨x,y,d,m,link,l⟩ := least_crossing _ _ _ h
  have p : ∀ i, 0 ≤ w i := by
    intro i
    have v := s.nn i;unfold fee at v;exact_mod_cast v
  obtain ⟨e,P,jp,le⟩ := cheaper p link
  have v := m.least _ m.left _ m.right m.separate e (jp.usable s.nn)
  have bounds := account s k same m l jp (Close.refl ..) (Close.refl ..) (by linarith)
  exact ⟨x,m.left,y,m.right,m.separate,P,bounds.1,jp.travel,bounds.2.trans
    (by linarith only [front_upper s.low e])⟩
end
end DD.Scale
