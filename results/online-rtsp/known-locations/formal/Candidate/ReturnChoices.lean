import Candidate.RealShared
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
    {vs : List V} {R H W T U : Rat} {P : V → Prop} {rem : List V}

abbrev Alternates (V : Type) := List V × V × List V × List V

def roadPair (a : Alternates V) := a.2.2.1++a.2.2.2
def reversedPair (a : Alternates V) := a.2.2.2.reverse++a.2.1::a.2.2.2
def qualifies (X : List V) (o : V) (l : List V) := X.all (fun v => decide (v∈o::l))

def amend (d : Space V) (o : V) (X raw line : List V) :=
  let order := recordFirst (X.erase o) raw
  if qualifies X o raw && decide (via d o o order≤via d o o line) then order else line

def bestExit (d : Space V) (o : V) (X : List V) (a : Alternates V) (J : Nat) :=
  amend d o X (reversedPair a) (amend d o X (roadPair a)
    (amend d o X a.1 (Route.nearOrder d X o (method J))))

theorem qualify_eq : qualifies X o l=true ↔ X⊆o::l := by
  simp only [qualifies,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h _ m => h _ m,fun h _ m => h m⟩

theorem amended (home : o∈X) (nd : X.Nodup) (n : Near d X o line) (raw : List V) :
    let f := amend d o X raw line
    Near d X o f ∧ via d o o f≤via d o o line ∧ (X⊆o::raw → via d o o f≤via d o o raw) := by
  dsimp only [amend];split
  · rename_i w
    have ⟨hit,cheap⟩ := Bool.and_eq_true_iff.mp w
    have ⟨v,e⟩ := restrict_path home nd (qualify_eq.mp hit) d
    have j := of_decide_eq_true cheap
    exact ⟨⟨v,fun z m => Rat.le_trans j (n.2 z m)⟩,j,fun _ => e⟩
  · rename_i w
    refine ⟨n,Rat.le_refl,?_⟩
    intro hit
    have q := qualify_eq.mpr hit
    simp only [q,Bool.true_and,decide_eq_true_eq] at w
    have c := (restrict_path home nd hit d).2
    unfold uniqueVisits at c
    grind

theorem best_choice {J : Nat} (h : Geometry d pool o se s t (2*sparseFactor J))
    (home : o∈X) (nd : X.Nodup) (sub : X⊆backbone d pool se t o)
    (v : Alternates V) :
    let f := bestExit d o X v J
    Near d X o f ∧
      (X⊆o::v.1 → via d o o f≤via d o o v.1) ∧
      (X⊆o::roadPair v → via d o o f≤via d o o (roadPair v)) ∧
      (X⊆o::reversedPair v → via d o o f≤via d o o (reversedPair v)) := by
  have ⟨p,_,bound⟩ := amended home nd (h.near_subset sub nd home) v.1
  have ⟨q,small,row⟩ := amended home nd p (roadPair v)
  have ⟨r,s0,last⟩ := amended home nd q (reversedPair v)
  exact ⟨r,fun u => Rat.le_trans s0 (Rat.le_trans small (bound u)),
    fun u => Rat.le_trans s0 (row u),last⟩

omit [DecidableEq V] in
theorem undo_via (d : Space V) (x y : V) (l : List V) :
    via d x y l.reverse=via d y x l := by
  induction l generalizing x y with
  | nil => rw [List.reverse_nil,via_nil,via_nil];exact d.symm ..
  | cons z l ih =>
    rw [List.reverse_cons,via_step d y x z l,←ih x z]
    rw [via,length_join,via,show endpoint x (l.reverse++[z])=z from Route.via_endpoint ..,
      next_length,empty_length,d.symm z y]
    grind

omit [DecidableEq V] in
theorem both_lengths (d : Space V) (o : V) (w : Alternates V)
    (a : endpoint o w.2.2.1=w.2.1) (b : endpoint w.2.1 w.2.2.2=o) :
    via d o o (roadPair w)=length d o w.2.2.1+length d w.2.1 w.2.2.2 ∧
      via d o o (reversedPair w)=2*length d w.2.1 w.2.2.2 := by
  constructor
  · rw [roadPair,via_exact,length_join,endpoint_join,a,b,d.diag,Rat.add_zero]
  · let l := w.2.2.2
    let y := w.2.1
    have eq : via d o o (reversedPair w)=via d o y l.reverse+via d y o l := by
      change length d o ((l.reverse++y::l)++[o])=_
      rw [show l.reverse++y::l++[o]=(l.reverse++[y])++(l++[o]) by simp,
        length_join,Route.via_endpoint]
      rfl
    rw [eq,undo_via]
    unfold l y;rw [via_exact,b,d.diag];grind

end OnlineRTSP.Geo

