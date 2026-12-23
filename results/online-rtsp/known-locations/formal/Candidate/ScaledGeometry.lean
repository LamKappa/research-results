import Candidate.TransportCells
namespace OnlineRTSP.Dilation
open Network Geo
variable {V : Type} [DecidableEq V] {d d' : Network.Space V} {se : List (Geo.Ball V)}
    {s t : Geo.Stage V} {a b c : Geo.Ball V} {pool L : List V}
    {o x y : V} {k u v w K : Rat}


theorem Factor.totals (h : Factor k d d') (all : ∀ x,x∈pool) (nd : pool.Nodup)
    (se : List (Ball V)) (t : Stage V) :
    totalPrice d' pool (se.map (expand k)) (shift k t)=k*totalPrice d pool se t := by
  rw [totalPrice,totalPrice,label_map h.positive,sum_map,←sum_left]
  apply sumOn_congr;intro a _
  rw [muAt,h.cell_eq,muAt]
  exact h.cut all (nd.filter _)

theorem Factor.diameters (h : Factor k d d') (pool : List V) (se : List (Ball V)) (t : Stage V) :
    diamSum d' pool (se.map (expand k)) (shift k t)=k*diamSum d pool se t := by
  rw [diamSum,diamSum,label_map h.positive,sum_map,←sum_left]
  apply sumOn_congr;intro a _
  rw [h.cell_eq,h.diameter]

theorem Factor.links (h : Factor k d d') (w : Geometry d pool o se s t K) :
    linkSum d' pool (se.map (expand k)) (shift k s) (shift k t) o≤
      k*linkSum d pool se s t o := by
  rw [linkSum,linkSum,label_map h.positive,sum_map,←sum_left]
  apply sumOn_mono;intro a v
  rw [linkPrice,h.portals,h.center_eq,linkPrice]
  exact h.tree ((w.nd.filter _).filter _) (w.assembly.center v)

theorem Factor.geometry (h : Factor k d d') (p : Geometry d pool o se s t K) :
    Geometry d' pool o (se.map (expand k)) (shift k s) (shift k t) K := by
  refine ⟨p.nd,h.assembly p.assembly,?_,?_,?_,?_⟩
  · rw [h.spine];exact h.light p.sparse
  · intro x mx y my eq
    rw [h.same] at eq
    have v := Rat.mul_le_mul_of_nonneg_left (p.displacement x mx y my eq) h.nonnegative
    rw [h.project_eq,h.edge,h.edge];grind
  · intro x l hit sub
    have v := Rat.mul_le_mul_of_nonneg_left (p.diameter x l hit sub) h.nonnegative
    rw [h.diameters,h.length_eq];grind
  · intro x l hit sub
    have v := Rat.mul_le_mul_of_nonneg_left (p.link x l hit sub) h.nonnegative
    have y := h.links p
    rw [h.length_eq];grind

omit [DecidableEq V] in
theorem Factor.near (h : Factor k d d') {route points : List V}
    (q : Near d points o route) : Near d' points o route := by
  refine ⟨q.1,?_⟩
  intro l m
  have upper := Rat.mul_le_mul_of_nonneg_left (q.2 l m) h.nonnegative
  rw [via,h.length_eq,via,h.length_eq]
  unfold via at upper;grind

theorem normalized (a : Geometry d pool o se s t K) (all : ∀ x,x∈pool)
    {k : Rat} (h : Factor k d d') (unit : k*totalPrice d pool se t=1)
    {line : List V} (q : Near d (backbone d pool se t o) o line) :
    Geometry d' pool o (se.map (expand k)) (shift k s) (shift k t) K ∧
    totalPrice d' pool (se.map (expand k)) (shift k t)=1 ∧
    Near d' (backbone d' pool (se.map (expand k)) (shift k t) o) o line :=
  ⟨h.geometry a,(h.totals all a.nd se t).trans unit,by rw [h.spine];exact h.near q⟩

end OnlineRTSP.Dilation

