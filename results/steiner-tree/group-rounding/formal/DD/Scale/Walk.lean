import KSum.Routing
/-! Metric access in a specified set of physical edge IDs. In the analysis,
a path witnessing an optimal-forest comparison is restricted to that
forest. Reversal, concatenation, and reuse of edges preserve this fact. -/
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq E] {G : Network V E} {F H P Q : Finset E}
  {c : E → ℝ} {x y z : V} {a b : ℝ}

def Close (G : Network V E) (c : E → ℝ) (F : Finset E) (x y : V) (a : ℝ) :=
  ∃ P, P ⊆ F ∧ Reach G P x y ∧ bill c P ≤ a

theorem backwards (r : Reach G P x y) : Reach G P y x := by
  induction r with
  | refl => exact .refl
  | tail _ step ih => exact (Network.compose G (.tail .refl (G.adj_symm step)) ih)

theorem step {i : E} (mi : i ∈ P) (g : G.ends i = (x,y) ∨ G.ends i = (y,x)) :
    Reach G P x y := .tail .refl ⟨i,by simpa [active],g⟩

theorem edge {i : E} (G : Network V E) (mi : i ∈ P) : Reach G P (G.ends i).1 (G.ends i).2 :=
  step mi (.inl rfl)

omit [DecidableEq E] in
theorem price_nn (p : ∀ i, 0 ≤ c i) (H : Finset E) : 0 ≤ bill c H :=
  sum_nonneg (fun i _ => p i)

omit [DecidableEq E] in
theorem price_mono (p : ∀ i, 0 ≤ c i) (h : P ⊆ F) : bill c P ≤ bill c F :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => p i)

theorem insertion (p : ∀ i, 0 ≤ c i) (e : E) (F : Finset E) :
    bill c (insert e F) ≤ c e + bill c F := by
  by_cases m : e ∈ F
  · rw [insert_eq_of_mem m];exact le_add_of_nonneg_left (p _)
  · exact (sum_insert m).le

namespace Close
theorem refl (G : Network V E) (c : E → ℝ) (F : Finset E) (x : V) :
    Close G c F x x 0 := ⟨∅,empty_subset _,.refl,by simp [bill]⟩
theorem flip (p : Close G c F x y a) : Close G c F y x a :=
  let ⟨P,h,r,b⟩ := p
  ⟨P,h,backwards r,b⟩
theorem relax (p : Close G c F x y a) (l : a ≤ b) : Close G c F x y b :=
  let ⟨P,h,r,u⟩ := p
  ⟨P,h,r,u.trans l⟩
theorem within (p : Close G c F x y a) (v : F ⊆ H) : Close G c H x y a :=
  let ⟨P,h,r,b⟩ := p
  ⟨P,h.trans v,r,b⟩
theorem connected (p : Close G c F x y a) : Reach G F x y :=
  let ⟨_,h,r,_⟩ := p
  reach_mono _ h r
theorem nn (p : Close G c F x y a) (u : ∀ i, 0 ≤ c i) : 0 ≤ a :=
  let ⟨_,_,_,b⟩ := p
  (price_nn u _).trans b
theorem join (p : Close G c F x y a) (q : Close G c F y z b) (u : ∀ i, 0 ≤ c i) :
    Close G c F x z (a+b) := by
  obtain ⟨P,h,r,v⟩ := p
  obtain ⟨Q,k,s,w⟩ := q
  exact ⟨P ∪ Q,union_subset h k,(reach_mono G subset_union_left r).trans
    (reach_mono G subset_union_right s),(bill_union_le _ _ _ u).trans (add_le_add v w)⟩
theorem one {i : E} (m : i ∈ F) (g : G.ends i = (x,y) ∨ G.ends i = (y,x)) (c : E → ℝ) :
    Close G c F x y (c i) :=
  ⟨{i},singleton_subset_iff.mpr m,step (mem_singleton_self _) g,by simp [bill]⟩
end Close

def fee (w : E → ℚ) (i : E) : ℝ := w i
omit [DecidableEq E] in
theorem nn {w : E → ℚ} (p : ∀ i, 0 ≤ w i) : ∀ i, 0 ≤ fee w i := by
  intro i;unfold fee;exact_mod_cast p i

variable [DecidableEq V] {w : E → ℚ} {l : List E}

theorem found {q : Distance.Quote E} (p : ∀ i, 0 ≤ w i)
    (h : Distance.shortest G l w x y = some q) : Close G (fee w) l.toFinset x y q.1 := by
  have v := Distance.shortest_sound p h
  exact ⟨_,fun _ mi => List.mem_toFinset.mpr ((Distance.shortest_walk h).2.1 (List.mem_toFinset.mp mi)),v.1,v.2⟩

theorem least (p : ∀ i, 0 ≤ w i) (h : Close G (fee w) l.toFinset x y a) :
    ∃ q, Distance.shortest G l w x y = some q ∧ (q.1:ℝ) ≤ a := by
  obtain ⟨_,v,r,b⟩ := h
  obtain ⟨q,k,s⟩ := Distance.shortest_complete_of_subset p v r
  exact ⟨q,k,s.trans b⟩
end
end DD.Scale
