import Candidate.GroupBySite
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

variable {bags : List (Parcel V)} {line : List V} {trip : Trip V}

theorem box_charge (d : Space V) (x o : V) (l : List V) (b : List (Parcel V)) :
    via d x o (unpack (ordered b l)) ≤ via d x o l+sumOn (ordered b l) (fee d) := by
  induction l generalizing x with
  | nil => change via d x o []≤via d x o []+0;grind
  | cons y l ih =>
    have move := via_entry d x o y (unpack (ordered b (y::l)))
    have u := travel_join d y y o (unpack (bin b y)) (unpack (ordered b l))
    have v := bin_sum d y b
    have h := ih y
    have e : unpack (ordered b (y::l))=unpack (bin b y)++unpack (ordered b l) :=
      List.flatMap_append
    rw [e] at move
    rw [e,via_step d x o y l,show ordered b (y::l)=bin b y++ordered b l from rfl,sum_append]
    grind

theorem boxes (d : Space V) (o : V) (nd : (o::line).Nodup)
    (cover : ∀ a∈bags, a.1∈o::line) :
    let l := unpack (ordered bags (o::line))
    l.Perm (unpack bags) ∧ via d o o l≤via d o o line+sumOn bags (fee d) := by
  have a := arranged nd cover
  have h := box_charge d o o (o::line) bags
  rw [sum_perm a,via_step d o o o line,d.diag,Rat.zero_add] at h
  exact ⟨a.flatMap_right Prod.snd,h⟩

def luggage (stops : List (Station V)) (trail : List (Output V)) :=
  ((stops.zip trail).map (fun z => (z.1.1,z.2.1.2.2))).filter (fun a => !a.2.isEmpty)

omit [DecidableEq V] in
theorem bag_cons (a : Station V) (p : Output V) (l : List (Station V)) (r : List (Output V)) :
    luggage (a::l) (p::r)=if p.1.2.2=[] then luggage l r else
        (a.1,p.1.2.2)::luggage l r := by
  cases e : p.1.2.2 <;> simp [luggage,e]

omit [DecidableEq V] in
theorem unload {d0 : Space V} (nd : stations.length=trace.length) :
    unpack (luggage stations trace)=spare trace ∧
    sumOn (luggage stations trace) (fee d0)=rings d0 stations trace := by
  induction stations generalizing trace with
  | nil =>
    have : trace=[] := List.length_eq_zero_iff.mp nd.symm
    subst trace;exact ⟨rfl,rfl⟩
  | cons a l ih =>
    cases trace with
    | nil => contradiction
    | cons z r =>
      obtain ⟨e,f⟩ := ih (Nat.succ.inj nd)
      rw [bag_cons,rings_cons,show spare (z::r)=z.1.2.2++spare r from rfl]
      split
      · rename_i m;rw [m,via_nil,d0.diag,List.nil_append,Rat.zero_add];exact ⟨e,f⟩
      · exact ⟨congrArg (fun t => z.1.2.2++t) e,congrArg (fun t => via d0 a.1 a.1 z.1.2.2+t) f⟩

omit [DecidableEq V] in
theorem baggage {y0 : List V} (m : (x,y0)∈luggage stations trace) :
    x∈stations.map Prod.fst ∧ y0≠[] ∧ ∃ a∈stations, ∃ z∈trace, a.1=x ∧ z.1.2.2=y0 ∧
        (a,z)∈stations.zip trace := by
  obtain ⟨m,p⟩ := List.mem_filter.mp m
  obtain ⟨⟨a,z⟩,q,e⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨i,j⟩ := List.of_mem_zip q
  exact ⟨List.mem_map.mpr ⟨a,i,rfl⟩,by simpa using p,a,i,z,j,rfl,rfl,q⟩

end OnlineRTSP.Listing

