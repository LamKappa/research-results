import Word3.RankWeighted
import Word3.RankNested

/-! The extra W1 correction test can be removed. Supply the single
instruction computing its exact value, maintaining all the resident
labels and registers. The other tests are unchanged. -/
set_option autoImplicit false
namespace BOne.Physical
open Word3 Word3.Ram Word3.Rank Word3.Rank.Deploy Word3.Rank.ScanRam
variable {p k r s w j : ℕ} [Fact p.Prime] (J : Job p k) {u I src : Store}
def zeroProbe : Evaluation := ⟨.atom (.const 0 0),fun _ => 16⟩

theorem zero_score (hs : 0 < s) :
    J.score I r s w zeroProbe j 0 u := by
  refine ⟨set u 0 0,16,?_,le_rfl,?_,?_,?_⟩
  · exact Run.atom (a:=.const 0 0) hs (Nat.zero_le w)
  · exact set_same _ _ _
  · exact fun i hi _ => set_ne _ _ (by omega : i ≠ 0)
  · intro i hi
    apply set_ne
    unfold Job.static header at hi
    omega

theorem no_probe {E : Type} {S : Returns E p J.dim J.ell} (h : S.items = ∅) (hs : 0 < s) :
    J.Probes src I r s w S zeroProbe zeroProbe 16 := by
  constructor
  · intro m _ _ _ _ _
    have e : S.total = 0 := by simp [Returns.total,h]
    rw [e]
    exact zero_score J hs
  · intro i _
    refine ⟨?_,fun _ _ _ => le_rfl⟩
    intro j _ _ m _ _ _ _ _
    have hQ := (J.D.finish_nested S k J.h J.l i).2.2
    simp only [Data.tailChecks,hQ,Returns.restrict,Returns.trial,Returns.total,
      retained,h,Finset.filter_empty,Finset.sum_empty]
    exact zero_score J hs

end BOne.Physical
