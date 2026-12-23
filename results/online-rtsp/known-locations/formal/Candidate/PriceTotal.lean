import Candidate.PostedPrices
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}


theorem ticket_sum {A : Type} (L : List A) (a b c : A → Rat) :
    sumOn L (fun y => a y+b y-c y)+sumOn L c=sumOn L a+sumOn L b := by
  rw [←sumOn_add,←sumOn_add]
  exact sumOn_congr _ (fun _ _ => by grind)

theorem Geometry.quotes (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (unseen : ∃ v ∈ pool, time < r v)
    (sub : X ⊆ backbone d pool se t o) (nd : X.Nodup) (prices : Posted d pool se t o X r time rack)
    (history : Benchmark d pool se s t o X p time rack)
    (e : Shadow d pool se t o X r time C p j w) :
    ∃ f g, Route.localLaw rack w f g X ∧
      sumOn X f + Route.toll d false w ≤ C-time+12*tau*C ∧
      sumOn X g + totalPrice d pool se t + outward d se t o p ≤ C+6*tau*C := by
  have q := h.affordable all clock pos unseen sub prices history e
  let f := fun x => (q x).choose.1
  let g := fun x => (q x).choose.2
  have u (x : V) (m : x ∈ X) := (q x).choose_spec m
  have solo (x : V) (m : x ∈ X) (eq : house d se t x=none) : f x=0 ∧ g x=0 := by
    unfold f g;rw [(u _ m).2.1 eq];exact ⟨rfl,rfl⟩
  have atC (a : Ball V) (m : a ∈ labelList se t) (k : center d se t o a ∈ X) :=
    (u _ k).2.2 a (cell_iff.mp (contact_iff.mp (h.assembly.center m)).1).2
  have cap := premium_cap h clock
  refine ⟨f,g,fun x m => (u _ m).1,?_,?_⟩
  · have y (a : Ball V) (_m : a ∈ labelList se t) :
        0 ≤ younger d se t o p time a+premium d pool se s t o p a := by
      have n : 0 ≤ younger d se t o p time a := nn_sum (fun _ _ => internal_positive ..)
      have := premium_nn d pool se s t o p a;grind
    have lim := collect_by_group h.assembly nd sub (f:=f) (fun x m eq => (solo _ m eq).1)
      (fun a m k => (atC a m k).1) y
    rw [sumOn_add] at lim
    have := e.tail;grind
  · have y (a : Ball V) (m : a ∈ labelList se t) :
        0 ≤ original d se t o p a+premium d pool se s t o p a-muAt d pool se t a := by
      have := premium_floor h all clock m;grind
    have lim := collect_by_group h.assembly nd sub (f:=g) (fun x m eq => (solo _ m eq).2)
      (fun a m k => (atC a m k).2) y
    have b := ticket_sum (labelList se t) (original d se t o p) (premium d pool se s t o p)
      (muAt d pool se t)
    have z : sumOn (labelList se t) (original d se t o p)+outward d se t o p ≤ C := by
      rw [original,outward,inside_sum h.assembly.coarse h.assembly.data]
      exact clock.length
    unfold totalPrice;grind

end OnlineRTSP.Geo
