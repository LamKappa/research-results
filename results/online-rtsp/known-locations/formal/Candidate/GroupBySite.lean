import Candidate.WalkCost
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

abbrev Parcel (V : Type) := V × List V

def bin (list : List (Parcel V)) (x : V) := list.filter (fun a => decide (a.1=x))
def ordered (list : List (Parcel V)) (centers : List V) := centers.flatMap (bin list)
def unpack (list : List (Parcel V)) := list.flatMap Prod.snd
def fee (d : Space V) (p : Parcel V) := via d p.1 p.1 p.2

variable {p0 : Parcel V} {l0 : List (Parcel V)} {route : List V}

theorem drop_earlier (a : p0.1 ∉ route) (l0 : List (Parcel V)) :
    ordered (p0::l0) route=ordered l0 route := by
  induction route with
  | nil => rfl
  | cons x t ih =>
    have n : p0.1≠x := fun e => a (List.mem_cons.mpr (.inl e))
    change bin (p0::l0) x++ordered (p0::l0) t=bin l0 x++ordered l0 t
    rw [ih (fun m => a (.tail _ m))]
    simp [bin,n]

theorem extract_at (a : p0.1∈route) (clean : route.Nodup) (l0 : List (Parcel V)) :
    (ordered (p0::l0) route).Perm (p0::ordered l0 route) := by
  induction route with
  | nil => contradiction
  | cons x t ih =>
    have ⟨left,nd⟩ := List.nodup_cons.mp clean
    change (bin (p0::l0) x++ordered (p0::l0) t).Perm (p0::(bin l0 x++ordered l0 t))
    by_cases n : p0.1=x
    · have c : bin (p0::l0) x=p0::bin l0 x := by simp [bin,n]
      rw [c,drop_earlier (by rwa [n]),List.cons_append]
    · have c : bin (p0::l0) x=bin l0 x := by simp [bin,n]
      rw [c]
      exact ((ih ((List.mem_cons.mp a).resolve_left n) nd).append_left _).trans List.perm_middle

theorem arranged (clean : route.Nodup) (covered : ∀ a∈l0, a.1∈route) :
    (ordered l0 route).Perm l0 := by
  induction l0 with
  | nil => simp [ordered,bin]
  | cons p l ih =>
    exact (extract_at (covered _ (.head _)) clean l).trans
      ((ih (fun a e => covered a (.tail _ e))).cons p)

omit [DecidableEq V] in
theorem travel_join (d : Space V) (x y z : V) (l m : List V) :
    via d x z (l++m) ≤ via d x y l+via d y z m := by
  have k : (l++m).Sublist (l++y::m) := List.Sublist.append_left (.cons _ (.refl _)) _
  have v := via_subsequence d x z k
  have u : via d x z (l++y::m)=via d x y l+via d y z m := by
    rw [via,show l++y::m++[z]=(l++[y])++(m++[z]) by simp,length_join,Route.via_endpoint];rfl
  rw [u] at v;exact v

omit [DecidableEq V] in
theorem parcel_sum (d : Space V) (o : V) (same : ∀ p∈l0, p.1=o) :
    via d o o (unpack l0)≤sumOn l0 (fee d) := by
  induction l0 with
  | nil =>
    change via d o o []≤0;rw [via_nil,d.diag];exact Rat.le_refl
  | cons a l ih =>
    have k := ih (fun p m => same _ (.tail _ m))
    have u := travel_join d o o o a.2 (unpack l)
    change via d o o (a.2++unpack l)≤via d a.1 a.1 a.2+sumOn l (fee d)
    rw [same a (.head _)];exact Rat.le_trans u (Rat.add_le_add_left.mpr k)

theorem bin_sum (d : Space V) (o : V) (l : List (Parcel V)) :
    via d o o (unpack (bin l o))≤sumOn (bin l o) (fee d) :=
  parcel_sum d o (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)

end OnlineRTSP.Listing

