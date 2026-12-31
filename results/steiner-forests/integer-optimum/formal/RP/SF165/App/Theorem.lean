import RP.SF165.App.Forest
import RP.SF165.Ledger.SheetGrant
import RP.SF165.Rate.LocalCharge.Final

/-! End-to-end ledger, with no side conditions on the input graph,
its public history, or its optimum partition. -/
namespace R65
noncomputable section

theorem income_ledger : Ledger.Earns := by
  intro V E D _ _ _ _ _ _ _ _ _ _ _ _ g P F h Y T a Z b key L s τ z M
  exact Ledger.grant M (fun N _ _ HJ HP W => Rate.LocalCharge.instant M N HJ HP W)

theorem full_procurement : App.Funds Rate.p3 :=
  Ledger.pays_all income_ledger Rate.p3

theorem c21_nodes : Valid (App.algorithm Rate.p3 App.span) :=
  App.approved App.stopped full_procurement

theorem c21_ratio : Correct (16563/10000) App.concrete :=
  App.after_billing income_ledger

theorem c21_physical : AllInputs App.concrete := together c21_ratio App.concrete_bits

theorem c21 : Target :=
  ⟨App.concrete,c21_ratio,App.concrete_bits⟩

end
end R65
