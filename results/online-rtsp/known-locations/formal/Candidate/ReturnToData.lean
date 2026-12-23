import Candidate.ScriptScale
namespace OnlineRTSP.Dilation
open Network Geo
variable {V : Type} [DecidableEq V] {d d' : Network.Space V} {se : List (Geo.Ball V)}
    {s t : Geo.Stage V} {a b c : Geo.Ball V} {pool L : List V}
    {o x y : V} {k u v w K : Rat}


open Drive
variable {n : Nat} {data : Data n} {r : Calendar n}
    {f : (Site n → Rat) → Script (Site n)}

omit [DecidableEq V] in
theorem Factor.back (h : Factor k d d') (q : 0<w) (inv : w*k=1) : Factor w d' d := by
  refine ⟨q,fun x y => ?_⟩
  rw [h.edge,unscale inv]

theorem translate (p : 0<k) (q : 0<w) (inv : w*k=1)
    (zero : ZeroWork data)
    (h : Runs (Network.geometry (convert k p data)) (changeClock k (reveal r)) none 0
      (f (changeClock k (reveal r))) none u)
    (all : (done (f (changeClock k (reveal r)))).Perm (sites n)) :
    let out := issue (restore k w f (reveal r))
    Good data r out ∧ makespan data out≤w*u := by
  have a := ((scales data p).back q inv).run h
  rw [show changeClock w (changeClock k (reveal r))=reveal r from funext fun _ => unscale inv,
    Rat.mul_zero] at a
  exact Drive.complete zero a (by rw [restore,same_customers];exact all)

theorem original_bound (data : Data n) (r : Calendar n) (p : 0<k) (q : 0<w) (inv : w*k=1)
    (v : Rat) (price : u≤v*OPT (convert k p data) (changeClock k r)) :
    w*u≤v*OPT data r := by
  have b := Rat.mul_le_mul_of_nonneg_left price (Rat.le_of_lt q)
  rw [optimum_scales,←Rat.mul_assoc,Rat.mul_comm w v,Rat.mul_assoc,unscale inv] at b
  exact b

end OnlineRTSP.Dilation

