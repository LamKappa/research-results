import DD.Scale.Walk
import KSum.Trees

/-! Normalization of a comparison with all routes restricted to its
own physical support. Prices outside the support are for analysis only. -/
namespace DD.Scale
open KSum Physical Normalize Finset
noncomputable section
variable {V E : Type} [DecidableEq E] {G : Network V E} {c : E → ℝ}
  {F P : Finset E} {x y : V} {a : ℝ}

def restricted (c : E → ℝ) (F : Finset E) (i : E) :=
  if i ∈ F then c i else bill c F + 1

theorem safe (n : ∀ i, 0 ≤ c i) (F : Finset E) : ∀ i, 0 ≤ restricted c F i := by
  intro i
  rw [restricted];split
  · exact n i
  · linarith only [price_nn n F]

theorem clean_price (c : E → ℝ) (s : P ⊆ F) :
    bill (restricted c F) P = bill c P :=
  sum_congr rfl fun _ u => ite_eq_left (s u)

theorem bounded_path (n : ∀ i, 0 ≤ c i) (c0 : Reach G F x y)
    (m : Route G (restricted c F) x y a) : Close G c F x y a := by
  rcases le_total (bill c F) a with p|p
  · exact ⟨F,Subset.refl _,c0,p⟩
  obtain ⟨P,l,b⟩ := m
  have sub : P ⊆ F := by
    intro i h
    by_contra q
    have e : restricted c F i ≤ bill c F :=
      (single_le_sum (s:=P) (fun j _ => safe n F j) h).trans (b.trans p)
    rw [restricted,ite_eq_right q] at e
    linarith
  exact ⟨P,sub,l,(clean_price c sub).symm.trans_le b⟩

theorem joint {i j : BTree V} {b : ℝ} (n : ∀ i, 0 ≤ c i)
    (l : i.Routed (Route G c)) (u : Route G c x i.root a)
    (r : j.Routed (Route G c)) (v : Route G c x j.root b) :
    Route G c i.rep j.rep (a+i.near+(b+j.near)) := by
  have m := route_add G c n u (i.near_routed _ (route_zero G c)
    (fun p q => route_add G c n p q) l)
  have k := route_add G c n v (j.near_routed _ (route_zero G c)
    (fun p q => route_add G c n p q) r)
  obtain ⟨P,e,w⟩ := m
  exact route_add G c n ⟨P,backwards e,w⟩ k

theorem physical_tree [DecidableEq V] {T : Finset V}
    (n : ∀ i, 0 ≤ c i) (ne : T.Nonempty) (r : spans G F T) :
    ∃ t : BTree V, t.Nonneg ∧ t.Routed (Route G (restricted c F)) ∧
      t.labels.toFinset = T ∧ t.cost ≤ bill c F := by
  obtain ⟨P,s,h,k⟩ := forest_spanning G F
  obtain ⟨x,m⟩ := ne
  obtain ⟨t,w,u,w0,_,l,d,_,p⟩ := rooted_normalization G (restricted c F)
    (safe n F) T P x h ⟨x,m,.refl⟩
  rw [clean_price c s] at d
  refine ⟨t,u,l,?_,(le_add_of_nonneg_left w0).trans (d.trans (price_mono n s))⟩
  ext v
  rw [List.mem_toFinset,p]
  exact ⟨And.left,fun y => ⟨y,(k ..).mpr (r _ m _ y)⟩⟩
end
end DD.Scale
