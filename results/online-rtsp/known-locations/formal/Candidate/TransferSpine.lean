import Candidate.RoadLists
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

def exclusive (P Q : List V) := P.filter (fun x => decide (x∉Q))
def frontLine (z : V) (rest Q : List V) := z::(exclusive rest Q ++ Q.erase z)

theorem single_assignment (z : V) (np : (z::P).Nodup) (nq : Q.Nodup) :
    (frontLine z P Q).Nodup ∧
      ∀ x,x∈frontLine z P Q ↔ x=z ∨ x∈P ∨ x∈Q := by
  obtain ⟨absent,nd⟩ := List.nodup_cons.mp np
  constructor
  · refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨nd.filter _,nq.erase _,?_⟩⟩
    · intro hit
      rcases List.mem_append.mp hit with a|b
      · exact absent (List.mem_filter.mp a).1
      · exact (nq.mem_erase_iff.mp b).1 rfl
    · intro x v y m eq
      exact of_decide_eq_true (List.mem_filter.mp v).2 (eq ▸ List.mem_of_mem_erase m)
  · intro x
    rw [frontLine,List.mem_cons,List.mem_append,exclusive,List.mem_filter,decide_eq_true_eq,
      nq.mem_erase_iff];grind

theorem transfer_all (a : NamedPair d X o j W P Q) (nd : X.Nodup)
    (part : P=taken++z::todo) :
    (exclusive taken Q++frontLine z todo Q).Perm X := by
  have n := a.clear1
  rw [part] at n
  obtain ⟨u,v,c⟩ := List.nodup_append.mp n
  obtain ⟨nu,eq⟩ := single_assignment z v a.clear2
  have sep : (exclusive taken Q++frontLine z todo Q).Nodup := by
    refine List.nodup_append.mpr ⟨u.filter _,nu,?_⟩
    intro y hit b g e
    subst b
    obtain ⟨m,r⟩ := List.mem_filter.mp hit
    have k := of_decide_eq_true r
    rcases (eq y).mp g with rfl|w|w
    · exact c _ m _ (.head _) rfl
    · exact c _ m _ (.tail _ w) rfl
    · exact k w
  apply (List.perm_ext_iff_of_nodup sep nd).mpr
  intro y
  have present : y∈X ↔ y∈P ∨ y∈Q :=
    ⟨a.cover y,fun e => e.elim (fun w => a.fit1 w) (fun w => a.fit2 w)⟩
  rw [present,part,List.mem_append,eq,exclusive,List.mem_filter,decide_eq_true_eq,
    List.mem_append,List.mem_cons]
  grind

theorem transfer_back (a : NamedPair d X o j W P Q) (nd : X.Nodup) :
    (exclusive P Q++Q).Perm X := by
  have n : (exclusive P Q++Q).Nodup := by
    refine List.nodup_append.mpr ⟨a.clear1.filter _,a.clear2,?_⟩
    intro x v y m eq;subst y
    exact of_decide_eq_true (List.mem_filter.mp v).2 m
  apply (List.perm_ext_iff_of_nodup n nd).mpr
  intro y
  have present : y∈X ↔ y∈P ∨ y∈Q :=
    ⟨a.cover y,fun e => e.elim (fun w => a.fit1 w) (fun w => a.fit2 w)⟩
  rw [present,List.mem_append,exclusive,List.mem_filter,decide_eq_true_eq];grind

omit [DecidableEq V] in
theorem through_vertex (d : Space V) (o x y : V) (l p : List V) :
    via d o y (l++x::p)=via d o x l+via d x y p := by
  induction l generalizing o with
  | nil => rw [List.nil_append,via_step,via_nil]
  | cons a l ih =>
    rw [List.cons_append,via_step,ih,via_step d o x a l,Rat.add_assoc]

omit [DecidableEq V] in
theorem drop_vertex (d : Space V) (o x y : V) (l p : List V) :
    via d o y (l++p)≤via d o x l+via d x y p := by
  rw [←through_vertex]
  exact via_subsequence _ _ _ ((List.Sublist.cons _ (List.Sublist.refl p)).append_left l)

theorem transfer_budget (a : NamedPair d X o j W P Q) (part : P=taken++z::todo) :
    via d o z taken + via d z o (frontLine z todo Q)≤Route.toll d true W+Route.toll d false W := by
  have first := a.cost1
  rw [part,through_vertex] at first
  have rest := drop_vertex d z j o (exclusive todo Q) (Q.erase z)
  have leg := via_subsequence d z j (show (exclusive todo Q).Sublist todo from List.filter_sublist)
  have last := via_subsequence d j o (show (Q.erase z).Sublist Q from List.erase_sublist)
  have back := a.cost2
  rw [frontLine,via_step,d.diag,Rat.zero_add];grind

end OnlineRTSP.Geo

