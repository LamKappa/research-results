import StaticCore.Degree
namespace OnlineRTSP.Join
open Network

variable {V E : Type} [DecidableEq V] {p : Instance V E} {l : List E} {x : E → Rat}

def triple (u v w : V) : Mask V := fun i => point u i ^^ (point v i ^^ point w i)

theorem triple_need {u v w : V} (hu : oddVertex p u=true) (hv : oddVertex p v=true)
    (hw : oddVertex p w=true) :
    rhs p (triple u v w)=true := by
  unfold oddVertex at *
  unfold triple;rw [rhs_plus,rhs_plus,hu,hv,hw];rfl

def Faces (p : Instance V E) (l : List E) (u v w : V) :=
  ∀ i ∈ l, atVertex p u i=true →
    (atVertex p v i ^^ atVertex p w i)=true

theorem triple_price {u v w : V} (h : Faces p l u v w) (pos : ∀ i ∈ l, 0 < x i)
    {i : E} (m : i ∈ l) :
    chooseOn (cross p (triple u v w)) x i + chooseOn (atVertex p u) x i ≤
      chooseOn (atVertex p v) x i+chooseOn (atVertex p w) x i := by
  have t := h _ m
  have n := pos _ m
  have eq : cross p (triple u v w) i =
        (atVertex p u i ^^ (atVertex p v i ^^ atVertex p w i)) := by
    unfold triple;rw [cross_plus,cross_plus];rfl
  unfold chooseOn
  rw [eq];grind

theorem triple_lower {u v w : V}
    (h : Faces p l u v w) (pos : ∀ i ∈ l, 0 < x i) (ok : Feasible p l x)
    (hu : Tight p l x (point u)) (hv : Tight p l x (point v)) (hw : Tight p l x (point w)) :
    Tight p l x (triple u v w) ∧ ∀ i ∈ l, ¬(atVertex p v i=true ∧ atVertex p w i=true) := by
  have q := triple_need (p:=p) (u:=u) (v:=v) (w:=w) hu.1 hv.1 hw.1
  let A := fun i => chooseOn (cross p (triple u v w)) x i + chooseOn (atVertex p u) x i
  let B := fun i => chooseOn (atVertex p v) x i + chooseOn (atVertex p w) x i
  have lo : ∀ i ∈ l, A i ≤ B i := fun _ m => triple_price h pos m
  have a : sumOn l A=bill l (cross p (triple u v w)) x+1 := by
    unfold A;rw [sumOn_add,←hu.2];rfl
  have b : sumOn l B=1+1 := by
    unfold B;rw [sumOn_add]
    change bill l (cross p (point v)) x+bill l (cross p (point w)) x=_
    rw [hv.2,hw.2]
  have lower := ok.odd _ q
  have m := sumOn_mono l lo
  have upper : sumOn l B ≤ sumOn l A := by grind
  refine ⟨⟨q,by grind⟩,?_⟩
  intro i mem both
  have e := equal_when_equal lo upper i mem
  have c := pos i mem
  have y := h i mem
  unfold A B chooseOn at e
  rw [both.1,both.2] at y e
  grind

theorem true_incident {v : V} {i : E} (h : atVertex p v i=true) :
    ∃ u, u≠v ∧ endsAt (p.ends i) v u := by
  unfold atVertex cross point at h
  by_cases e : (p.ends i).1=v
  · exact ⟨(p.ends i).2,by grind,.inl ⟨e,rfl⟩⟩
  · exact ⟨(p.ends i).1,e,.inr ⟨rfl,by grind⟩⟩

theorem eq_incidence {i : E} (ne : (p.ends i).1≠(p.ends i).2) (v : V) :
    atVertex p v i=true ↔ incident (p.ends i) v := by
  unfold incident atVertex cross point;grind

theorem internal_triangle {u v w : V} (uv : v ≠ u) (uw : w ≠ u) (vw : v ≠ w)
    {i : E} (m : endsAt (p.ends i) u v) : internal p (triple u v w) i=true := by
  unfold internal triple point
  rcases m with ⟨a,b⟩|⟨a,b⟩ <;> simp only [a,b] <;> grind

theorem outside_triangle {u v w : V} {i : E} (ne : (p.ends i).1≠(p.ends i).2)
    (h : atVertex p u i=true → (atVertex p v i ^^ atVertex p w i)=true)
    (l : atVertex p v i≠true) (r : atVertex p w i≠true) :
    internal p (neg (triple u v w)) i=true := by
  have no : atVertex p u i≠true := by grind
  unfold Ne at l r no
  rw [eq_incidence ne] at l r no
  unfold incident at l r no
  unfold internal neg triple point
  grind

theorem bipartite {u v w : V} (uv : v ≠ u) (uw : w ≠ u) (vw : v ≠ w)
    {e : E} (edge : e ∈ l) (ends : endsAt (p.ends e) u v)
    (nl : ∀ i ∈ l, (p.ends i).1≠(p.ends i).2)
    (h : Faces p l u v w) (pos : ∀ i ∈ l, 0 < x i) (ok : Feasible p l x)
    (hu : Tight p l x (point u)) (hv : Tight p l x (point v)) (hw : Tight p l x (point w))
    (nosplit : ∀ s, Tight p l x s → ¬ BothSides p l s) :
    ∀ i ∈ l, incidentRow p v i + incidentRow p w i=1 := by
  obtain ⟨t,notBoth⟩ := triple_lower h pos ok hu hv hw
  intro i m
  have one : atVertex p v i=true ∨ atVertex p w i=true := by
    by_cases a : atVertex p v i=true
    · exact .inl a
    by_cases b : atVertex p w i=true
    · exact .inr b
    exact False.elim (nosplit _ t ⟨⟨e,edge,internal_triangle uv uw vw ends⟩,
      i,m,outside_triangle (nl i m) (h _ m) a b⟩)
  have two := notBoth i m
  unfold incidentRow;grind

end OnlineRTSP.Join
