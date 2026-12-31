import DD.Window
import DD.Subproblem

/-! Continuous estimate, group LP, and algorithmic guarantee on one
bounded-scale child. There is no library hypothesis about the price
function. The last declaration is used at every scale of the graph. -/
namespace DD
open KSum Physical Normalize Clock Finset Groups Price
noncomputable section
variable {V E I : Type} [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {G : Network V E} {r : V} {U : Finset V} {body : I → Finset V}
    {c : E → ℝ} {k : ℕ} {F : I → Finset E} {idx : List I} {x : I → ℝ}

omit [DecidableEq I] in
theorem continuous_comparison {J : Finset I} {t : BTree V} {w R : ℝ}
    (nd : t.labels.Nodup) (nt : t.Nonneg) (hw : 0 ≤ w) (large : t.cost+w < R)
    (rates : Twig.Rates J body x (Twig.labels t)) :
    ∃ y ≤ beta * (t.cost+w),
      Tail 0 (fun u => avg J body x u (Twig.labels t) (Twig.price R t w)) y :=
  Twig.integral_form treeComparison nd nt hw large rates

theorem group_vector [Fintype E]
    (h : Valid idx.toFinset body x U k) (hc : ∀ i, 0 ≤ c i)
    (col : ∀ i ∈ idx.toFinset, spans G (F i) (insert r (body i))) :
    ∃ P, Tree G (insert r U) P ∧
      bill c P ≤ beta * ∑ i ∈ idx.toFinset, x i * bill c (F i) :=
  any_vector treeComparison h hc col

theorem bounded_scale {B : Finset E} {S : List V} {vs : List V}
    {es : List E} {w : E → ℚ} {R : ℝ}
    (ve : ∀ v, v ∈ vs) (ee : ∀ e, e ∈ es)
    (rho : ℕ) (pos : 0 < rho)
    (ne : S.toFinset.Nonempty) (nr : r ∉ S.toFinset)
    (hc : ∀ i, 0 ≤ w i) (rn : 0 ≤ R)
    (att : ∀ v, Route G (fun e => (w e:ℝ)) r v (rho*(2*R)))
    (sep : Apart G (fun e => (w e:ℝ)) (insert r S.toFinset) R)
    (sp : spans G B (insert r S.toFinset)) :
    let P := Subproblem.purchase G w vs es S r (Subproblem.lengthLimit rho)
    spans G P (insert r S.toFinset) ∧
    bill (fun e => (w e:ℝ)) P ≤ (beta+η)*bill (fun e => (w e:ℝ)) B :=
  Subproblem.capped treeComparison ve ee rho pos ne nr hc rn att sep sp
end
end DD
