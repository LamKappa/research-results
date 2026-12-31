import DD.LLP.Merge
import DD.Group.Split
import DD.Group.Separation
namespace DD.Groups
open KSum Physical Normalize Finset Clock LLP Price

variable {V I E : Type} [DecidableEq V] [DecidableEq I] [DecidableEq E]
    {H : Network V E} {U : List V} {B : Finset E} {r : V}
    {vs : List V} {ids : List I} {G : I → Finset V} {single : V → I}
    {l : ℕ} {d R : ℝ} {w : E → ℚ} {pay : I → Finset V → Finset E}

theorem group_prices (m : Complete G U ids (2*l-2) single) (ll : 2 ≤ l)
    (hc : ∀ i, 0 ≤ w i) (p : ∀ i ∈ ids.toFinset, ∀ A ⊆ G i,
        BestBuy H r (fun e => (w e:ℝ)) (G i) A (pay i A))
    (dn : 0 ≤ d) (att : ∀ v, Route H (fun e => (w e:ℝ)) r v (l*d)) :
    Scheme ids.toFinset G (fun i => bill (fun e => (w e:ℝ)) (pay i (G i)))
      H (fun e => (w e:ℝ)) U.toFinset r l d := by
  refine ⟨ll,dn,fun e => by exact_mod_cast hc e,att,?_⟩
  intro T sub ne bound
  obtain ⟨i,hi,eq⟩ := m.present T sub ne bound
  have im := List.mem_toFinset.mpr hi
  refine ⟨i,im,eq,fun F span => (p _ im _ (Subset.refl _)).2 F ?_⟩
  intro v h
  exact ⟨r,mem_insert_self ..,span v (mem_insert_of_mem (eq ▸ h)) r (mem_insert_self ..)⟩

/-- Algebraic bounded-scale guarantee on the same output. The two
remaining arguments specify the per-tree estimate and the concrete
bounded-rank subroutine, not an external partition or LP solution. -/
theorem subproblem (est : Twig.Comparison)
    (m : Complete G U ids (2*l-2) single) (ll : 2 ≤ l)
    (ne : U.toFinset.Nonempty) (nr : r ∉ U.toFinset)
    (hc : ∀ i, 0 ≤ w i)
    (p : ∀ i ∈ ids.toFinset, ∀ A ⊆ G i,
        BestBuy H r (fun e => (w e:ℝ)) (G i) A (pay i A))
    (dn : 0 ≤ d) (rn : 0 ≤ R) (sm : d ≤ (2/3:ℝ)*η*R)
    (att : ∀ v, Route H (fun e => (w e:ℝ)) r v (l*d))
    (sep : Apart H (fun e => (w e:ℝ)) (insert r U.toFinset) R)
    (sp : spans H B (insert r U.toFinset)) :
    let bought := entry G U ids single w pay
    spans H bought (insert r U.toFinset) ∧
    bill (fun e => (w e:ℝ)) bought ≤ (beta+η)*bill (fun e => (w e:ℝ)) B := by
  have model := group_prices m ll hc p dn att
  have root := from_graph model ne sp
  obtain ⟨z,hz,h⟩ := root.valid m.contained m.size
  apply assembly est m hc p hz sp
  let v := fun e => (w e:ℝ)
  have both := mass_lower model.fees sep ne nr sp rn
  have ep : 0 ≤ (2/3:ℝ)*η := by norm_num [η]
  have eq : ((dot ids.toFinset (fun i => gross w pay i (G i)) z : ℚ):ℝ) =
      ∑ i ∈ ids.toFinset, bill v (pay i (G i)) * (z i:ℝ) := by
    simp only [dot,gross,v,bill,Rat.cast_sum,Rat.cast_mul]
  rw [eq]
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left both ep,
    mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg (α:=ℝ) U.toFinset.card)])

end DD.Groups
