import DD.Scale.Walk

/-! A route with a list of traversals in reverse order. The weight used
in a prefix comparison is a sum of traversal prices; physical costs are
always charged on sets and hence no larger. -/
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq E]

inductive Trip (G : Network V E) (c : E → ℝ) (F : Finset E) (x : V) :
    V → ℝ → Finset E → Prop
  | home : Trip G c F x x 0 ∅
  | last {v y : V} {a : ℝ} {P : Finset E} {e : E} :
    Trip G c F x v a P → e ∈ F → (G.ends e = (v,y) ∨ G.ends e = (y,v)) →
      Trip G c F x y (a+c e) (insert e P)
variable {G : Network V E} {F H P : Finset E} {x y : V} {c : E → ℝ} {a b : ℝ}
namespace Trip
variable (s : Trip G c F x y a P)
include s
theorem sub : P ⊆ F := by
  induction s with
  | home => exact empty_subset _
  | last _ m _ ih => exact insert_subset_iff.mpr ⟨m,ih⟩

theorem travel : Reach G P x y := by
  induction s with
  | home => exact .refl
  | @last v y a P e _ m o ih =>
    exact .tail (reach_mono G (subset_insert ..) ih) ⟨e,by simp [active],o⟩

theorem cost (p : ∀ i, 0 ≤ c i) : bill c P ≤ a := by
  induction s with
  | home => simp [bill]
  | @last v y a P e _ m o ih =>
    exact (insertion p e P).trans (by linarith only [ih])
theorem usable (p : ∀ i, 0 ≤ c i) : Close G c F x y a := ⟨_,s.sub,s.travel,s.cost p⟩
theorem nonneg (p : ∀ i, 0 ≤ c i) : 0 ≤ a := (s.usable p).nn p
end Trip

variable {w : E → ℚ}
theorem of_walk {l : List E} (p : Distance.Walk G x y l) (u : l.toFinset ⊆ F) :
    Trip G (fee w) F x y (((l.map w).sum:ℚ):ℝ) l.toFinset := by
  induction p with
  | start => simpa using (Trip.home (G:=G) (c:=fee w) (F:=F) (x:=x))
  | @step v t k i h e ih =>
    rw [List.toFinset_cons,insert_subset_iff] at u
    have t := Trip.last (ih u.2) u.1 e
    rw [List.map_cons,List.sum_cons,Rat.cast_add,add_comm,List.toFinset_cons]
    exact t

theorem cheaper [DecidableEq V] (p : ∀ i, 0 ≤ w i) (s : Close G (fee w) F x y a) :
    ∃ b P, Trip G (fee w) F x y b P ∧ b ≤ a := by
  classical
  have eq : F.toList.toFinset = F := toList_toFinset _
  obtain ⟨q,h,u⟩ := least p (show Close G (fee w) F.toList.toFinset x y a by rw [eq];exact s)
  obtain ⟨r,sub,_,d⟩ := Distance.shortest_walk h
  refine ⟨_,_,of_walk r ?_,?_⟩
  · exact fun _ m => mem_toList.mp (sub (List.mem_toFinset.mp m))
  · rw [←d];exact u

def Splits (G : Network V E) (c : E → ℝ) (F : Finset E)
    (x y v : V) (a : ℝ) :=
  ∃ p q, 0 ≤ p ∧ 0 ≤ q ∧ p+q = a ∧ Close G c F x v p ∧ Close G c F v y q

theorem half {v : V} (h : Splits G c F x y v a) (m : a ≤ b) :
    Close G c F x v (b/2) ∨ Close G c F y v (b/2) := by
  obtain ⟨p,q,_,_,eq,i,j⟩ := h
  rcases le_total p (b/2) with u|u
  · exact .inl (i.relax u)
  · exact .inr (j.flip.relax (by linarith))
end
end DD.Scale
