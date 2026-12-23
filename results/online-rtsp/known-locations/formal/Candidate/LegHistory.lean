import Candidate.MarchBudget
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}
variable {a0 : Station V} {stations rest : List (Station V)}
    {parts : V → List V} {home x y : V} {trace : List (Output V)}

theorem frame_stations (g : Book) (d : Space V) (pool : List V) (π : V → Rat)
    (u : State V) (l : List (Station V)) :
    (frame g d pool π u l).2.map Prod.snd=l := by
  induction l generalizing u with
  | nil => rfl
  | cons y l ih => exact congrArg (List.cons y) (ih _)

end OnlineRTSP.Listing

