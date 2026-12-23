import Candidate.NearOrder
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}
variable {x y o : V} {K : Rat} {l : List V}


theorem scale_nonnegative (j : Nat) : 0 ≤ 2*sparseFactor j := by
  have v := scale_ge j
  have p := Rat.mul_nonneg (by decide +kernel : 0 ≤ (10:Rat)^116)
    (by grind : 0 ≤ scale j)
  unfold sparseFactor;grind

def method (j : Nat) := Route.halfAccuracy (2*sparseFactor j) (scale_nonnegative j)

def initialOrder (d : Space V) (pool : List V) (o : V) (j : Nat) :=
  let se := seeds d pool (sparseFactor j)
  let t := (choosePair d pool o j).2
  Route.nearOrder d (backbone d pool se t o) o (method j)

theorem Geometry.near_subset {J : Nat} (h : Geometry d pool o se s t (2*sparseFactor J))
    {X : List V} (sub : X ⊆ backbone d pool se t o) (nd : X.Nodup) (root : o ∈ X) :
    Near d X o (Route.nearOrder d X o (method J)) :=
  Route.close_to_best _ (Route.inherited h.sparse sub) nd root

theorem Geometry.near_full {J : Nat} (h : Geometry d pool o se s t (2*sparseFactor J)) :
    Near d (backbone d pool se t o) o (Route.nearOrder d (backbone d pool se t o) o (method J)) :=
  h.near_subset (fun _ q => q) (h.nd.filter _) (back_iff.mpr ⟨h.assembly.root,atRoot ..⟩)

theorem priced {J : Nat} (d : Space V) (nd : pool.Nodup) (full : ∀ i, i ∈ pool)
    (o : V) (big : 77*epochs ≤ J) :
    let se := seeds d pool (sparseFactor J)
    let q := choosePair d pool o J
    let line := initialOrder d pool o J
    Near d (backbone d pool se q.2 o) o line ∧
      (∀ l, completeWalk pool o l →
        via d o o line+totalPrice d pool se q.2 ≤ (1+6*tau)*length d o l) ∧
      (∀ l, completeWalk pool o l →
        sumOn (labelList se q.2) (fun a => allowance d pool se q.1 q.2 o (moves o l) a+
          2*diameter d (cell d pool se q.2 a)) ≤ 3*tau*length d o l) := by
  have h := prepare d nd (full o) J big
  exact ⟨h.near_full,fun _ closed => h.total_bound full closed h.near_full,
    fun _ closed => h.total_error closed⟩

theorem price_for_model {n : Nat} (d : Data n) :
    let D := geometry d
    let pool := sites n
    let t := (choosePair D pool none layers).2
    let se := seeds D pool (sparseFactor layers)
    let order := initialOrder D pool none layers
    Near D (backbone D pool se t none) none order ∧
    ∀ l, completeWalk pool none l →
      via D none none order + totalPrice D pool se t ≤ (1+6*tau)*length D none l := by
  have r := priced (J:=layers) (geometry d) (Bit.unique_sites n) all_sites none (by decide +kernel)
  exact ⟨r.1,r.2.1⟩

end OnlineRTSP.Geo
