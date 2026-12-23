import Candidate.Clasp
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

def seeds (wing : Wing) (avail slack : Strip) : List Status :=
  wing.endX.flatMap fun x =>
    (wing.endY x).flatMap fun y =>
      (slack.ends (12/1000)).flatMap fun sigma =>
        (avail.ends (2/100)).flatMap fun a =>
          (axes wing.factor (wing.need x y)).flatMap fun s =>
            (choicesWhen s a).map fun j => atVertex x y sigma s a j zeroP

def stencil (g : Area) := seeds g.wing g.avail g.slack
def splitGrid (g : Area) := table universe4 (stencil g)

def fixedPart (Q : Rat) (v : Status) : Record16 :=
  ⟨1,v.x,3/2-(v.levels 0+v.levels 1),Q+v.levels 2-v.levels 1,
    1+alpha*(1+v.x+v.levels 3)+v.levels 2,v.sigma,v.y,
    fun i => -v.debits i,v.levels 2,zeroP⟩

def variablePart (frame : Simplex) (k : Index) : Record16 :=
  ⟨0,0,0,0,0,0,0,fun i => 3/2*frame k i,0,frame k⟩

def accountFor (g : Area) (pair : Index×Status) : Status := {pair.2 with masses:=g.space pair.1}

theorem shape_eq (g : Area) :
    g.corners=(splitGrid g).map (accountFor g) := by
  simp only [Area.corners,splitGrid,table,stencil,seeds,List.flatMap_assoc,List.map_flatMap,
    List.flatMap_map,List.map_map,Function.comp_def,accountFor,atVertex]

theorem account_at (g : Area) (u : Index×Status) (Q : Rat) :
    atStatus Q (accountFor g u) =
    couple (·+·) (variablePart g.space u.1) (fixedPart Q u.2) := by
  have q (x y : Rat) : x-y=x+ -y := by grind
  simp only [atStatus,accountFor,couple,variablePart,fixedPart,zeroP,Rat.zero_add,Rat.add_zero,q]

def proxy (g : Area) (Q : Rat) (v : Index×Status) :=
  couple stitch (variablePart g.space v.1) (fixedPart Q v.2)

theorem surrogate {v : Status} (q : G0.corners[i]?=some v) :
    ∃ y, (splitGrid G0)[i]?=some y ∧ v=accountFor G0 y := by
  rw [shape_eq,List.getElem?_map] at q
  obtain ⟨a,b,rfl⟩ := Option.map_eq_some_iff.mp q
  exact ⟨_,b,rfl⟩

end OnlineRTSP.Deterministic.Columns

