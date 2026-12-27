import Candidate.Offline2087.Menu

namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network
variable {V : Type} [DecidableEq V] {vs H : List V} {d : Space V}
    {p : V → Rat} {o : V} {g : Graph V} {bs : List (Graph V)} {θ D : Rat}

def interpolate (vs : List V) (d : Space V) (p : V → Rat) (o : V)
    (Q : Rat) (g l : Graph V) := best vs d p o Q (menu vs o g l)

theorem fragment_exists (full : ∀ x, x ∈ vs) (n : ∀ v ∈ vs, 0 ≤ p v)
    (dia : Diameter d D) (a : Packed [o] g) (r : o ∈ H) (home : H ⊆ o::vertices g)
    (u : Chapters H bs) (lo : 0 < θ) (hi : θ ≤ 1) :
    ∃ w ∈ menu vs o g bs.flatten,
      gain vs p H + θ*gain vs (newGain p H) (sources bs.flatten) ≤ gain vs p (o::w) ∧
      via d o o w ≤ sumOn g (fare d)+θ*sumOn bs.flatten (fare d)+4*D := by
  have m (v) (h : v ∈ vs) : 0 ≤ newGain p H v := by
    unfold newGain;have := n _ h;split <;> grind
  by_cases pos : 0 < sumOn bs.flatten (fare d)
  · obtain ⟨b,x,v,k,f⟩ := block m bs.flatten d lo hi pos
    obtain ⟨q,t,P,c⟩ := trimmed u r v dia
    let z := b++[stop x]++q
    have l : z ∈ fragments vs bs.flatten := fragments_complete full v t
    have seen := earn (q:=b++[stop x]) n a home P (fun _ h => List.mem_append_left _ h)
    rw [stop_seen] at seen
    refine ⟨pathOf o (g++z),List.mem_map.mpr ⟨z,l,rfl⟩,
      Rat.le_trans (Rat.add_le_add_left.mpr f) seen,?_⟩
    rw [(play d (join_attached a home P)).1,sum_append]
    grind
  · have fee : sumOn bs.flatten (fare d)=0 :=
      Rat.le_antisymm (by grind) (nn_sum (fun _ _ => d.pos ..))
    refine ⟨pathOf o (g++bs.flatten),List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩,?_,?_⟩
    · have hit := earn n a home u.packed (q:=bs.flatten) (fun _ k => k)
      have bound := Rat.mul_le_mul_of_nonneg_right hi (gain_nn m (sources bs.flatten))
      rw [Rat.one_mul] at bound
      exact Rat.le_trans (Rat.add_le_add_left.mpr bound) hit
    · rw [(play d (join_attached a home u.packed)).1,sum_append,fee]
      have nn := Rat.le_trans (d.pos o o) (dia o o)
      grind

theorem capture (full : ∀ x, x ∈ vs) (n : ∀ v ∈ vs, 0 ≤ p v)
    (dia : Diameter d D) (a : Packed [o] g) (r : o ∈ H) (home : H ⊆ o::vertices g)
    (u : Chapters H bs) (lo : 0 < θ) (hi : θ ≤ 1)
    {Q : Rat} (target : Q ≤ gain vs p H + θ*gain vs (newGain p H) (sources bs.flatten)) :
    Succeeds vs d p o Q (sumOn g (fare d)+θ*sumOn bs.flatten (fare d)+4*D)
      (interpolate vs d p o Q g bs.flatten) := by
  obtain ⟨w,m,e,c⟩ := fragment_exists full n dia a r home u lo hi
  have price := Rat.le_trans target e
  exact best_valid (Rat.le_trans price (limits n _)) m ⟨price,c⟩

/-- The length bound refers to a real walk ending at the physical root. -/
theorem closes {w : List V} {Q B : Rat} (h : Succeeds vs d p o Q B w) :
    endpoint o (w++[o])=o ∧
    sumOn (moves o (w++[o])) (fare d) ≤ B ∧
    Q ≤ gain vs p (o::w) := by
  rw [endpoint_join];exact ⟨rfl,h.2,h.1⟩

end Offline2087.Quota
