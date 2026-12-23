import Candidate.ShorterFirst
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {m : V → Rat} {spec : Route.Accuracy}

theorem omitted_eq (m : V → Rat) (X : List V)
    (eq : ∀ x, x ∈ o::path ↔ x ∈ o::raw) :
    Route.omitted X o m path=Route.omitted X o m raw := by
  apply sumOn_congr
  intro x _;simp only [eq]

theorem removed_eq (m : V → Rat) (X : List V) (l : List V)
    (eq : ∀ x, x ∈ o::path ↔ x ∈ o::raw) :
    Route.removed X o m path l=Route.removed X o m raw (l++[o]) := by
  apply sumOn_congr
  intro x _
  have e : x ∈ o::(l++[o]) ↔ x ∈ o::l := by simp;grind
  simp only [eq,e]

theorem selected_spec (sparse : Light d X spec.K) (nd : X.Nodup)
    (accuracy : spec.eps=Route.pairTolerance) (near : (o::line).Perm X)
    (small : via d o o line ≤ 45/100) (nonneg : ∀ x ∈ X, 0 ≤ m x) (price : 0 ≤ rate)
    (base : 1 ≤ (1+6*tau)*C) (zero : q=0 → rate=0) :
    SweepRoute d X o m q rate C line (selected d X o m q rate spec line) := by
  have root := near.subset (List.mem_cons_self ..)
  unfold selected
  split
  · rename_i p
    refine ⟨by simp,fun _ e => (List.mem_singleton.mp e).symm ▸ root,fun _ => rfl,
      fun no => False.elim (no p),?_,fun _ _ no => False.elim (no p)⟩
    rw [zero p,via_nil,d.diag,Rat.zero_mul,Rat.zero_add];exact Route.via_pos ..
  · rename_i nz
    split
    · rename_i z
      refine ⟨near.symm.nodup nd,near.subset,fun t => False.elim (nz t),fun _ _ => rfl,?_,
        fun _ _ _ no => False.elim (no z)⟩
      rw [z,Rat.zero_mul,Rat.add_zero];exact Rat.le_refl
    · rename_i a
      have ⟨p,k,u⟩ := Route.first_valid (m:=m) (rate:=rate) (spec:=spec) (d:=d) nd near
      have ⟨e,inside,v,b⟩ := shortens nd root k p d
      refine ⟨e,inside,fun t => False.elim (nz t),fun _ n => False.elim (a n),?_,?_⟩
      · rw [omitted_eq _ _ v]
        exact Rat.le_trans (Rat.add_le_add_right.mpr b) u
      · intro l incl _ _
        have inc : l++[o] ⊆ X := by
          intro x hit;rcases List.mem_append.mp hit with j|j
          · exact incl j
          · exact (List.mem_singleton.mp j).symm ▸ root
        rw [removed_eq _ _ _ v]
        exact Rat.le_trans b (Route.first_shortcut sparse nd accuracy near small nonneg price base
          (Route.via_endpoint ..) inc)

theorem SweepRoute.listed (h : SweepRoute d X o m q rate C line path) :
    (firstSites o q path).Nodup ∧ firstSites o q path ⊆ X ∧ via d o o (firstSites o q path)=via d o o path := by
  unfold firstSites;split
  · rename_i p;rw [h.skip p];exact ⟨.nil,by simp,rfl⟩
  · exact ⟨h.fresh,h.loc,by rw [via_step,d.diag,Rat.zero_add]⟩

end OnlineRTSP.Geo
