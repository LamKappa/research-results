import Candidate.ScheduledPaths
import Candidate.PaidThreshold
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {pairs : V → List V} {done : List V} {charge : V → Rat} {J : Nat}
    {g0 : Enclose.Book}
variable {P Q Xsub targets1 taken todo rear : List V} {j z h : V}
    {A0 : Deterministic.Launch} {u0 : Deterministic.GroupData V}
    {ticket : V×Route.Plan V} {W : Route.Series V} {req : V→Bool} {rack : V→Route.Tariff}
    {alt : Alternates V}

def outgoing (W : Route.Series V) : List V :=
  W.head?.map (fun a => a.2.2) |>.getD []
def incoming (W : Route.Series V) : List V := outgoing W.tail

def named (X : List V) (x : V) (l : List V) := recordFirst X (x::l)
def frontMap (X : List V) (o : V) (W : Route.Series V) := named X o (outgoing W)
def backMap (X : List V) (j : V) (W : Route.Series V) := named X j (incoming W)
def heldRoutes (line : List V) (j : V) (W : Route.Series V) : Alternates V :=
  (line,j,outgoing W,incoming W)

theorem named_spec (nd : X.Nodup) (x : V) (l : List V) :
    (named X x l).Nodup ∧ named X x l⊆X ∧
      ∀ v, v∈named X x l ↔ v∈X ∧ v∈x::l := by
  obtain ⟨_,u,e⟩ := first_record nd (x::l)
  exact ⟨u,fun _ m => ((e _).mp m).1,e⟩

theorem named_distance (nd : X.Nodup) (d : Space V) (a : Network.endpoint x l=y) :
    via d x y (named X x l)≤Network.length d x l := by
  have v := via_subsequence d x y (first_record nd (x::l)).1
  rw [via_step,d.diag,Rat.zero_add,via_exact d x y l,a,d.diag,Rat.add_zero] at v
  exact v

structure NamedPair (d : Space V) (X : List V) (o j : V) (W : Route.Series V)
    (P Q : List V) : Prop where
  first : Network.endpoint o (outgoing W)=j
  second : Network.endpoint j (incoming W)=o
  clear1 : P.Nodup
  clear2 : Q.Nodup
  fit1 : P⊆X
  fit2 : Q⊆X
  on1 : ∀ v, v∈P ↔ (true,v)∈Route.placements W
  on2 : ∀ v, v∈Q ↔ (false,v)∈Route.placements W
  cover : ∀ v∈X,v∈P ∨ v∈Q
  cost1 : via d o j P≤Route.toll d true W
  cost2 : via d j o Q≤Route.toll d false W
  match1 : Network.length d o (outgoing W)=Route.toll d true W
  match2 : Network.length d j (incoming W)=Route.toll d false W

theorem appointments (d : Space V) (nd : X.Nodup) (h : Route.Routing X req o j W) :
    NamedPair d X o j W (frontMap X o W) (backMap X j W) := by
  obtain ⟨l,m,rfl,a,b,_,_⟩ := h.extract
  obtain ⟨na,s1,p⟩ := named_spec nd o l
  obtain ⟨nb,s2,q⟩ := named_spec nd j m
  have cost := Route.joined_prices d o j l m
  have u (v : V) : v∈named X o l ↔ (true,v)∈Route.placements (Route.joined o j l m) :=
    ⟨fun k => (Route.joined_head ..).mpr ((p v).mp k).2,
     fun k => (p v).mpr ⟨h.localPath _ k,(Route.joined_head ..).mp k⟩⟩
  have w (v : V) : v∈named X j m ↔ (false,v)∈Route.placements (Route.joined o j l m) :=
    ⟨fun k => (Route.joined_tail ..).mpr ((q v).mp k).2,
     fun k => (q v).mpr ⟨h.localPath _ k,(Route.joined_tail ..).mp k⟩⟩
  refine ⟨a,b,na,nb,s1,s2,u,w,?_,?_,?_,cost.1.symm,cost.2.1.symm⟩
  · intro v mv
    obtain ⟨c,h⟩ := h.covers v mv
    cases c
    · exact .inr ((w v).mpr h)
    · exact .inl ((u v).mpr h)
  · rw [cost.1];exact named_distance nd d a
  · rw [cost.2.1];exact named_distance nd d b

end OnlineRTSP.Geo

