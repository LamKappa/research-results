import Word3.RankRows
import Word3.RankTrace

/-! An executable high-row scan. It constructs the field once, tabulates
each tested row, and obtains both the previous and the new scores from
grouped counts. The result identifies the same row as the semantic scan. -/

namespace Word3.Rank
namespace Rows

variable {p a d k h : ℕ} [Fact p.Prime] {A : Type}

def row (ha : 0 < a) (b : Vec p a) (uv : Dig p a × Dig p a) : Row p d :=
  asRow (coefficients ha b (Vector.ofFn uv.1) (Vector.ofFn uv.2) d).1

theorem row_eq (ha : 0 < a) (b : Dig p a) (uv : Dig p a × Dig p a) :
    row (d := d) ha (Vector.ofFn b) uv = wordRows ha b uv := by
  apply LinearMap.ext
  intro x
  change (dot x (read (coefficients _ _ _ _ d).1)).1 = _
  rw [dot_value]
  change _ = ∑ i, x i * coefficient ha b uv.1 uv.2 i.val
  apply Finset.sum_congr rfl
  intro i _
  rw [coefficients_value,read_vec,read_vec,read_vec]

def evaluated (p d K : ℕ) [Fact p.Prime] : Index p d K → Row p d :=
  let b := Vector.ofFn (selectedModulus p d K)
  row (degree_pos p d K) b

theorem evaluated_eq (p d K : ℕ) [Fact p.Prime] :
    evaluated p d K = menu p d K := funext fun _ => row_eq _ _ _

end Rows

namespace Data
variable {p d k h : ℕ} [Fact p.Prime] {A : Type} [DecidableEq A]

def preparedChecks (D : Data A p d) (P : Plan p d h 0) (k : ℕ) :
    Checks (Index p d (2*k)) :=
  let rows := Rows.evaluated p d (2*k)
  {first := ⟨p,1,D.byLengths P,fun i => D.byLengths (P.highStep (rows i))⟩
   second := ⟨p^k,p,D.byTypes P k,fun i => D.byTypes (P.highStep (rows i)) k⟩
   third := ⟨p^(2*k),p,D.assemble (D.directHistogram P k),
      fun i => D.assemble (D.directHistogram (P.highStep (rows i)) k)⟩}

theorem preparedChecks_eq (D : Data A p d) (P : Plan p d h 0) (hk : 0 < k) :
    D.preparedChecks P k = D.highChecks P k := by
  simp only [preparedChecks, highChecks, Rows.evaluated_eq, byLengths_eq, byTypes_eq _ _ hk,
    direct_eq _ _ hk]

def preparedScan (D : Data A p d) (P : Plan p d h 0) (k : ℕ) :=
  (D.preparedChecks P k).scan (order p d (2*k))

theorem preparedScan_eq {D : Data A p d} (P : Plan p d h 0) (hd : D.Valid)
    (hk : 0 < k) :
    D.preparedScan P k =
      some (chooseIndex p d (2*k) (D.highChecks P k),
        ⟨D.collision (D.highNext P k),D.bucket (D.highNext P k) k,D.cert (D.highNext P k) k⟩) := by
  rw [preparedScan,preparedChecks_eq _ _ hk]
  exact Checks.scan_of_pick (chooseIndex_spec (high_sound P hd hk)).1

end Data
end Word3.Rank
