import Candidate.ExactDecision
namespace OnlineRTSP.Polytope

variable {I : Type} [DecidableEq I]

def yes (pool l : List I) (i : I) (B K : Nat) (sep : Vec I → Option (Plane I)) :=
  (Stored.finiteSolver pool l (tolerance l.length K) ((B:Rat)+1)
    (inquire l i B (separationUnit l.length K) sep)).isSome

def check (pool l : List I) (i : I) (B K : Nat) (P : List (Plane I)) :=
  yes pool l i B K (scanPlanes l P (separationUnit l.length K))

variable {l pool : List I} {B K : Nat} {P : List (Plane I)} {i : I}

theorem yes_iff (all : ∀ i, i ∈ pool) (nd : l.Nodup) (m : i ∈ l)
    (width : modest l K P) (pos : 0 < K)
    {sep : Vec I → Option (Plane I)} (valid : selects l P B (separationUnit l.length K) sep) :
    yes pool l i B K sep=true ↔ Substantial l B P := by
  have cnt : 0 < l.length := List.length_pos_of_mem m
  have small := (separation_range l.length K).2.1
  have bounds (x : Vec I) (h : shell l B P (separationUnit l.length K) x) :
      ∀ i ∈ l, mag (x i) ≤ (B:Rat)+1 := by
    intro j u
    have w := h.1 _ u
    have a := Rat.natCast_nonneg (a:=B);unfold mag;grind
  have z := weak_feasibility nd cnt (tolerance_spec l.length K).1 (check_shell nd m valid) bounds
  rw [yes,Stored.solver_eq pool l all,Option.isSome_iff_exists]
  exact ⟨fun ⟨x,h⟩ => approximate_exact nd width pos (z.1 x h),
    fun ok => z.2 (thick_box nd width ok)⟩

theorem check_iff (all : ∀ i, i ∈ pool) (nd : l.Nodup) (m : i ∈ l)
    (width : modest l K P) (pos : 0 < K) :
    check pool l i B K P=true ↔ Substantial l B P :=
  yes_iff all nd m width pos (scan_right l P B _)

def face (a : Plane I) (P : List (Plane I)) := a::P

theorem last_face (l : List I) (B : Nat) (a : Plane I) (P : List (Plane I)) (x : Vec I) :
    valid l (boxed l B (face a P)) x ↔
      valid l (boxed l B P) x ∧ value l x a ≤ (a.limit:Rat) := by
  simp only [boxed,face,valid,List.forall_mem_append,List.forall_mem_cons];grind

omit [DecidableEq I] in
theorem pinned {P : List (Plane I)} {x : Vec I} {a : Plane I}
    (bound : bounded l P (B:Rat)) (ok : valid l P x)
    (optimal : ∀ y, valid l P y → (a.limit:Rat) ≤ value l y a)
    (tight : value l x a=(a.limit:Rat)) {h : Vec I} (flat : horizontal l P x h) :
    value l h a=0 := by
  have non (d : Vec I) (z : horizontal l P x d) : 0 ≤ value l d a := by
    by_cases small : value l d a < 0
    · have moved : ∃ j ∈ l, d j≠0 := by
        apply Classical.byContradiction
        intro never
        have e := dot_right_eq (l:=l) (x:=d) (y:=zero)
          (fun j m => Classical.byContradiction (fun bad => never ⟨j,m,bad⟩)) (normal a)
        rw [value,e,dot_zero] at small;grind
      obtain ⟨t,p,s,_⟩ := move_to_boundary bound ok moved z
      have k := optimal _ s
      rw [forward,tight] at k
      have gt := Rat.mul_lt_mul_of_pos_left small p
      grind
    exact Rat.not_lt.mp small
  have plus := non h flat
  have minus := non _ (either_direction flat)
  unfold value at *
  rw [dot_scale] at minus
  grind

theorem vertex_kept {P : List (Plane I)} {x : Vec I} {a : Plane I}
    (nd : l.Nodup)
    (ok : valid l (boxed l B (face a P)) x)
    (optimal : ∀ y, valid l (boxed l B P) y → (a.limit:Rat) ≤ value l y a)
    (v : isolated l (boxed l B (face a P)) x) :
    isolated l (boxed l B P) x := by
  have ⟨old,hi⟩ := (last_face ..).mp ok
  have eq := Rat.le_antisymm hi (optimal x old)
  intro d keep
  apply v
  intro b m t
  rcases List.mem_append.mp m with left|right
  · exact keep _ (List.mem_append.mpr (.inl left)) t
  · rcases List.mem_cons.mp right with rfl|inside
    · exact pinned (within_box nd B P) old optimal eq keep
    · exact keep _ (List.mem_append.mpr (.inr inside)) t

end OnlineRTSP.Polytope
