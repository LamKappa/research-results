import RP.SF165.Rate.Check

/-! Midpoint cuts. The line case explicitly folds both copies of its repeated
endpoint before testing the two barycentric weights. Thus collapsed charts
need no division by a vanishing determinant. -/
namespace R65.Rate

deriving instance DecidableEq for Point

inductive Edge | line | xy | xz | yz deriving DecidableEq

def Point.mid (x y : Point) : Point := ⟨(x.s+y.s)/2,(x.f+y.f)/2⟩

def Edge.left (p : Patch) : Edge → Patch
  | .line => tri ((p 0).mid (p 1)) (p 1) (p 1)
  | .xy => tri ((p 0).mid (p 1)) (p 1) (p 2)
  | .xz => tri ((p 0).mid (p 2)) (p 1) (p 2)
  | .yz => tri (p 0) ((p 1).mid (p 2)) (p 2)

def Edge.right (p : Patch) : Edge → Patch
  | .line => tri (p 0) ((p 0).mid (p 1)) ((p 0).mid (p 1))
  | .xy => tri (p 0) ((p 0).mid (p 1)) (p 2)
  | .xz => tri (p 0) (p 1) ((p 0).mid (p 2))
  | .yz => tri (p 0) (p 1) ((p 1).mid (p 2))

def Edge.lower (w : W3) : Edge → Prop
  | .line => w.x ≤ w.y+w.z
  | .xy => w.x ≤ w.y
  | .xz => w.x ≤ w.z
  | .yz => w.y ≤ w.z
instance (w : W3) (e : Edge) : Decidable (e.lower w) := by
  cases e <;> unfold Edge.lower <;> infer_instance

def Edge.toL (w : W3) : Edge → W3
  | .line => ⟨2*w.x,w.y+w.z-w.x,0⟩
  | .xy => ⟨2*w.x,w.y-w.x,w.z⟩
  | .xz => ⟨2*w.x,w.y,w.z-w.x⟩
  | .yz => ⟨w.x,2*w.y,w.z-w.y⟩

def Edge.toR (w : W3) : Edge → W3
  | .line => ⟨w.x-(w.y+w.z),2*(w.y+w.z),0⟩
  | .xy => ⟨w.x-w.y,2*w.y,w.z⟩
  | .xz => ⟨w.x-w.z,w.y,2*w.z⟩
  | .yz => ⟨w.x,w.y-w.z,2*w.z⟩

variable {e : Edge} {w : W3} {p : Patch}

theorem Edge.left_ok (hw : w.Good) (h : e.lower w) : (e.toL w).Good := by
  cases e <;> simp only [Edge.lower,Edge.toL,W3.Good] at * <;>
    repeat' first | constructor | linarith

theorem Edge.right_ok (hw : w.Good) (h : ¬e.lower w) : (e.toR w).Good := by
  cases e <;> simp only [Edge.lower,Edge.toR,W3.Good] at * <;>
    repeat' first | constructor | linarith

theorem Edge.left_eq (h : e = .line → p 2 = p 1) (w : W3) :
    Point.avg (e.toL w) (e.left p) = Point.avg w p := by
  cases e with
  | line =>
    simp only [Point.avg,W3.avg,left,toL,tri_zero,tri_one,tri_two,Point.mid,h rfl]
    congr 1 <;> ring
  | _ =>
    simp only [Point.avg,W3.avg,left,toL,tri_zero,tri_one,tri_two,Point.mid]
    congr 1 <;> ring

theorem Edge.right_eq (h : e = .line → p 2 = p 1) (w : W3) :
    Point.avg (e.toR w) (e.right p) = Point.avg w p := by
  cases e with
  | line =>
    simp only [Point.avg,W3.avg,right,toR,tri_zero,tri_one,tri_two,Point.mid,h rfl]
    congr 1 <;> ring
  | _ =>
    simp only [Point.avg,W3.avg,right,toR,tri_zero,tri_one,tri_two,Point.mid]
    congr 1 <;> ring

end R65.Rate
