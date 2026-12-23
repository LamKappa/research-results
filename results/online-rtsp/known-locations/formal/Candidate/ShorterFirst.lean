import Candidate.FirstShortcut
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}


def uniqueVisits (X : List V) (o : V) (raw : List V) := recordFirst (X.erase o) raw

theorem shortens (nd : X.Nodup) (root : o ∈ X) (sub : raw ⊆ X) (endAt : endpoint o raw=o)
    (d : Space V) :
    let l := uniqueVisits X o raw
    (o::l).Nodup ∧ o::l ⊆ X ∧ (∀ x, x ∈ o::l ↔ x ∈ o::raw) ∧
    via d o o l ≤ length d o raw := by
  have k := first_record (nd.erase o) raw
  let l := uniqueVisits X o raw
  have m (u : V) : u ∈ l ↔ (u≠o ∧ u ∈ X) ∧ u ∈ raw := by
    unfold l uniqueVisits;rw [k.2.2,nd.mem_erase_iff]
  have no : o ∉ l := fun z => ((m _).mp z).1.1 rfl
  refine ⟨List.nodup_cons.mpr ⟨no,k.2.1⟩,?_,?_,?_⟩
  · intro i h;rcases List.mem_cons.mp h with rfl|p
    · exact root
    · exact (m _ |>.mp p).1.2
  · intro i
    change i ∈ o::l ↔ _
    rw [List.mem_cons,m,List.mem_cons]
    by_cases t : i=o
    · simp [t]
    · simp only [t,false_or]
      exact ⟨And.right,fun j => ⟨⟨t,sub j⟩,j⟩⟩
  · have step := via_subsequence d o o k.1
    rw [via_exact d o o raw,endAt,d.diag,Rat.add_zero] at step;exact step

theorem restrict_path (root : o ∈ X) (nd : X.Nodup) (sub : X ⊆ o::line) (d : Space V) :
    (o::uniqueVisits X o line).Perm X ∧
    via d o o (uniqueVisits X o line) ≤ via d o o line := by
  have a : X.erase o ⊆ line := by
    intro i m;obtain ⟨k,z⟩ := nd.mem_erase_iff.mp m
    exact (List.mem_cons.mp (sub z)).resolve_left k
  obtain ⟨u,n,e⟩ := first_record (nd.erase o) line
  have f := (List.perm_ext_iff_of_nodup n (nd.erase o)).mpr
    (fun i => ⟨fun t => ((e i).mp t).1,fun t => (e i).mpr ⟨t,a t⟩⟩)
  exact ⟨(f.cons _).trans (List.perm_cons_erase root).symm,via_subsequence _ _ _ u⟩

def selected (d : Space V) (X : List V) (o : V) (profit : V → Rat) (q rate : Rat)
    (spec : Route.Accuracy) (line : List V) :=
  if q=0 then [] else
  if rate=0 then line else uniqueVisits X o (Route.firstPass d X o profit rate spec line)

def firstSites (o : V) (q : Rat) (line : List V) := if q=0 then [] else o::line

structure SweepRoute (d : Space V) (X : List V) (o : V) (m : V → Rat)
    (q rate C : Rat) (line path : List V) : Prop where
  fresh : (o::path).Nodup
  loc : o::path ⊆ X
  skip : q=0 → path=[]
  straight : q≠0 → rate=0 → path=line
  price : via d o o path+rate*Route.omitted X o m path ≤ via d o o line
  compete : ∀ l, l ⊆ X → q≠0 → rate≠0 →
    via d o o path ≤ via d o o l+rate*Route.removed X o m path l+Route.trackSlack*C

end OnlineRTSP.Geo
