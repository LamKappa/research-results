import Candidate.RealShared
import Candidate.CollectRings
import Candidate.SecondPrice
namespace OnlineRTSP.Geo
open Network Listing
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {a0 : Listing.Station V} {out : Listing.Output V} {parts : V → List V}
    {stops : List (Listing.Station V)} {tr : Listing.Trip V} {flat : Bool}
    {vs : List V} {R H W T U : Rat} {P : V → Prop} {rem : List V} {ask : Rat → Rat} {total : Rat}

variable {bags : List (Parcel V)} {J : Nat}

def wanted (pool : List V) (o : V) (bags : List (Parcel V)) :=
  pool.filter (fun x => decide (x=o) || decide (x∈bags.map Prod.fst))
def closeOrder (d : Space V) (pool : List V) (o : V) (bags : List (Parcel V))
    (line : List V) (J : Nat) :=
  reconnect d (wanted pool o bags) o line J
def finalList (d : Space V) (pool : List V) (o : V) (bags : List (Parcel V))
    (line : List V) (J : Nat) :=
  unpack (ordered bags (o::closeOrder d pool o bags line J))

theorem wanted_iff : x∈wanted pool o bags ↔ x∈pool ∧ (x=o ∨ x∈bags.map Prod.fst) := by
  simp [wanted]

theorem close_order (h : Geometry d pool o se s t (2*sparseFactor J))
    (full : ∀ x, x∈pool) (fixed : ∀ x∈bags.map Prod.fst, project d se t o x=x)
    (incl : bags.map Prod.fst ⊆ o::line) (p : d.d o u≤L) :
    let f := closeOrder d pool o bags line J
    HomeLine d pool o u (wanted pool o bags) f L ∧ via d o o f≤via d o o line := by
  let X := wanted pool o bags
  have root : o∈X := wanted_iff.mpr ⟨full _,.inl rfl⟩
  have nd : X.Nodup := h.nd.filter _
  have subset : X⊆o::line := by
    intro v m
    rcases (wanted_iff.mp m).2 with rfl|j
    · exact .head _
    · exact incl j
  have cover : X⊆backbone d pool se t o := by
    intro x m
    apply back_iff.mpr;refine ⟨full x,?_⟩
    rcases (wanted_iff.mp m).2 with rfl|j
    · exact atRoot ..
    · exact fixed _ j
  have near := h.near_subset cover nd root
  obtain ⟨good,k⟩ := restrict_path root nd subset d
  let a := recordFirst (X.erase o) line
  let b := Route.nearOrder d X o (method J)
  change HomeLine d pool o u X (if via d o o a ≤ via d o o b then a else b) L ∧
    via d o o (if via d o o a ≤ via d o o b then a else b) ≤ via d o o line
  split
  · rename_i e;exact ⟨⟨root,nd,⟨good,fun _ v => Rat.le_trans e (near.2 _ v)⟩,p⟩,k⟩
  · rename_i e
    have j : via d o o b≤via d o o a := by grind
    exact ⟨⟨root,nd,near,p⟩,Rat.le_trans j k⟩

theorem HomeLine.delivers (h : HomeLine d pool o u (wanted pool o bags) path L)
    (full : ∀ x,x∈pool) :
    let jobs := unpack (ordered bags (o::path))
    jobs.Perm (unpack bags) ∧ via d o o jobs≤via d o o path+sumOn bags (Listing.fee d) := by
  apply boxes d o (h.cheap.1.symm.nodup h.distinct)
  intro a m
  exact h.cheap.1.symm.subset (wanted_iff.mpr ⟨full _,.inr (List.mem_map.mpr ⟨a,m,rfl⟩)⟩)

theorem LocatedList.parcel (data : LocatedList d pool se t o parts stops)
    (run : PaidTrip d pool parts r o stops u time flat B H tr total)
    (pair : (a0,out)∈stops.zip tr.2.2) (m : x∈out.1.2.2) : project d se t o x=a0.1 := by
  induction run with
  | nil => contradiction
  | step l0 _ _ ih =>
    rcases List.mem_cons.mp pair with q|q
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
      exact (data.labelled _ (.head _)).all_at (l0.run.2.subset (List.mem_append_right _ m))
    · exact ih data.later q

theorem LocatedList.to_home (data : LocatedList d pool se t o parts stops)
    (run : PaidTrip d pool parts r o stops u time flat B H tr total) :
    InRoute d se t o u u [] (wanted pool o (luggage stops tr.2.2))
      (spare tr.2.2) (time+B) time B := by
  refine ⟨rfl,by rw [empty_length,Rat.add_zero];exact Rat.le_refl,?_⟩
  intro y m
  rcases (wanted_iff.mp m).2 with j|j
  · exact .inl j
  obtain ⟨⟨x,v⟩,k,rfl⟩ := List.mem_map.mp j
  obtain ⟨_,more,a,_,w,h,e,p,c⟩ := baggage k
  obtain ⟨z,l,z0⟩ := List.exists_cons_of_ne_nil more
  have f : z∈w.1.2.2 := by rw [p,z0];exact .head _
  exact .inr (.inr ⟨z,List.mem_flatMap.mpr ⟨w,h,f⟩,(data.parcel run c f).trans e⟩)

end OnlineRTSP.Geo

