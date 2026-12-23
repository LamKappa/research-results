import Candidate.OptionalCredit
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {rule : Ball V → List V × List V} {B : Rat}

variable {j : Drive.Journal V} {c : Cell}

variable {w : Nat}

theorem period_room (h : Geometry d pool o se s t (2*sparseFactor J))
    (all : ∀ v, v ∈ pool) (unit : totalPrice d pool se t=1)
    (path done : List V) (nn : 0 ≤ q) (paid : 0 ≤ B) (C y : Rat) (room : 0 ≤ y) :
    let H := firstSites o q path
    let cut := secondPass d pool se t o path done q J
    departure d pool se t o H q B + via d o o cut ≤ 1+y+delta C y ∨ q=0 := by
  by_cases z : q=0
  · exact .inr z
  left
  have bound := (second_price h path done q).2
  have k := (miss_bounds h all unit (o::path)).2
  have pos := Rat.mul_nonneg nn (show 0 ≤ 1-notVisited d pool se t o (o::path) by grind)
  dsimp only [firstSites,departure,delta]
  rw [ite_eq_right z,via_step,d.diag]
  grind

theorem Planned.late (_m : Planned d pool se t o c line path C)
    (h : Geometry d pool o se s t (2*sparseFactor J)) (all : ∀ v, v ∈ pool)
    (unit : totalPrice d pool se t=1) (clock : Dated d r pool o C p)
    (law : AllowedTarget w (via d o o line) c.target)
    (a : Sailed d pool se s t o (firstSites o (proportion c.target) path)
      (proportion c.target) (basis c.target) r j) :
    let x := via d o o line
    let q := proportion c.target
    let H := firstSites o q path
    let cut := secondPass d pool se t o path (Drive.done j.2.1) q J
    let Y := sumOn (labelList se t) (timesDue d se t o H (Drive.reads j) p)
    q*Y ≤ q*(1+x+delta C x-departure d pool se t o H q (basis c.target)-via d o o cut+8*tau*C) := by
  let x := via d o o line
  let q := proportion c.target
  let H := firstSites o q path
  have near := (second_price h path (Drive.done j.2.1) q).1
  have nn : 0 ≤ basis c.target := Rat.le_trans (by decide +kernel) law.2.2.1
  have sub := a.waiting h all law.1
  obtain ⟨nd,root,_⟩ := cut_set h (Drive.done j.2.1) H
  have cap : C ≤ 1+x+delta C x := by unfold delta;grind
  have ex := period_room h all unit path (Drive.done j.2.1) law.1 nn C x (Route.via_pos ..)
  rcases ex with room|z
  · have pay := h.known_bill all clock a.seen sub root nd near cap room
    apply Rat.mul_le_mul_of_nonneg_left _ law.1
    unfold x q H at *;grind
  · dsimp only;rw [z,Rat.zero_mul,Rat.zero_mul];exact Rat.le_refl

end OnlineRTSP.Geo
