import Candidate.Offline2087.Envelope

/-! Single-label marginal prices. The election of a comparison column
takes place over the entire support and is used only in the analysis. -/
namespace Offline2087.Offer
open OnlineRTSP

variable {A : Type}

structure Event (A : Type) where
  arc : A → Arc
  incoming : A → Bool
  rear : A → Bool

namespace Event
variable (v : Event A)
def remaining (x : A) := v.incoming x && !(v.rear x)
def payment (x : A) := if v.incoming x then (v.arc x).paidAt (v.rear x) else 0
def support (s : Mix A) := (s.rows.filter v.incoming).map v.arc

structure Marginal (s : Mix A) (u : Arc) (h σ c : Rat) : Prop where
  valid : u.Valid
  same : ∀ x ∈ s.rows, v.incoming x=true → Arc.Same u (v.arc x) ∧ (v.arc x).Valid
  ordinary : s.prob v.incoming ≤ (c/2)*basic u.band h σ
  ending : u.band=3 → s.prob v.remaining ≤ (c/2)*last h

variable {v} {s : Mix A} {u : Arc} {h σ c : Rat}

theorem maxColumn (m : v.Marginal s u h σ c) :
    ∃ y, Arc.Same u y ∧ y.Valid ∧ (y.band=3 → 0 ≤ y.excess) ∧
      ∀ x ∈ s.rows, v.incoming x=true → Arc.Same (v.arc x) y ∧
        (v.arc x).Valid ∧ (v.arc x).excess ≤ y.excess := by
  have all : ∀ t ∈ v.support s, Arc.Same u t ∧ t.Valid := by
    intro t p
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp p
    exact m.same x (List.mem_filter.mp r).1 (List.mem_filter.mp r).2
  obtain ⟨a,b,d,e⟩ := Arc.pick_ok m.valid _ all
  refine ⟨_,a,b,fun t => d (a.band.symm.trans t),?_⟩
  intro x t q
  obtain ⟨w,k⟩ := m.same x t q
  have sg (j : Nat) (hj : j<3) := (a.gradient j hj).trans (w.gradient j hj).symm
  exact ⟨⟨a.cost.trans w.cost.symm,a.band.trans w.band.symm,a.child.trans w.child.symm,
    a.parent.trans w.parent.symm,a.measure.trans w.measure.symm,sg⟩,k,
    e _ (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨t,q⟩,rfl⟩)⟩

theorem mean_bound (m : v.Marginal s u h σ c) :
    ∃ y, Arc.Same u y ∧ y.Valid ∧ s.avg v.payment ≤ (c/2)*y.top h σ := by
  obtain ⟨y,w,p,b,q⟩ := maxColumn m
  refine ⟨y,w,p,?_⟩
  by_cases lastBand : y.band=3
  · have two (x) (t : x ∈ s.rows) : v.payment x ≤
        (if v.incoming x then y.gross else 0) + (if v.remaining x then y.excess else 0) := by
      by_cases a : v.incoming x
      · obtain ⟨same,valid,k⟩ := q x t a
        have z := (Arc.exposed valid same k (v.rear x)).2
        unfold payment remaining
        cases f : v.rear x <;> simp only [a,f,lastBand] at * <;> grind
      · unfold payment remaining;grind
    have z := s.mono two
    rw [s.add,s.weighted,s.weighted] at z
    have l := Rat.mul_le_mul_of_nonneg_right m.ordinary p.base
    have t := Rat.mul_le_mul_of_nonneg_right
      (m.ending (w.band.symm.trans lastBand)) (b lastBand)
    rw [Arc.top,weight,ite_eq_left lastBand]
    rw [←w.band] at l
    grind
  · have one (x) (t : x ∈ s.rows) :
        v.payment x ≤ if v.incoming x then y.gross+y.excess else 0 := by
      by_cases a : v.incoming x
      · obtain ⟨same,valid,k⟩ := q x t a
        have z := (Arc.exposed valid same k (v.rear x)).2
        rw [ite_eq_right (by grind)] at z
        rw [payment,ite_eq_left a,ite_eq_left a];exact z
      · rw [payment,ite_eq_right a,ite_eq_right a];exact Rat.le_refl
    have z := s.mono one
    rw [s.weighted] at z
    have l : 0 ≤ y.gross+y.excess := by
      have x := (p.value_safe (R:=y.misses) (Price.residual_unit y.X y.first).1 Rat.le_refl).1
      unfold Arc.excess;grind
    have b := Rat.mul_le_mul_of_nonneg_right m.ordinary l
    rw [Arc.top,weight,ite_eq_right lastBand]
    rw [←w.band] at b;grind

end Event

theorem simultaneous {s : Mix A} {x y : Arc} {u v : Event A} {h σ c : Rat}
    (op : x.Opposite y) (left : u.Marginal s x h σ c) (right : v.Marginal s y h σ c)
    (nc : 0 ≤ c) (p : Phase x.band h σ) :
    ∃ price, Tax.capped x.band x.X x.Y price ∧
      s.avg (fun k => u.payment k+v.payment k) ≤ c*x.cost*(basic x.band h σ+fraction h*price) := by
  obtain ⟨i,a,b,f⟩ := Event.mean_bound left
  obtain ⟨j,z,w,r⟩ := Event.mean_bound right
  have t := a.reorient z op b w
  have side := t.cap
  rw [a.band,a.child,a.parent] at side
  refine ⟨_,side,?_⟩
  rw [s.add]
  have estimate := t.estimate (h:=h) (σ:=σ) (by rw [a.band];exact p)
  rw [a.cost,a.band] at estimate
  have bill := Rat.mul_le_mul_of_nonneg_left estimate (show 0 ≤ c/2 by grind)
  grind

end Offline2087.Offer
