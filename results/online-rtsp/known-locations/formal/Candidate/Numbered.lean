import Candidate.GeometryMachine
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}


def Ordered (pool : List V) (se : List (Ball V)) (s : Stage V) :=
  ∀ i ∈ se, pool.idxOf (s.rep i).1 ≤ pool.idxOf i.1

theorem Ordered.first (h : Ordered pool se s) 
    (e : Basis pool se) (m : a ∈ labelList se s) :
    a ∈ se ∧ s.rep a=a ∧ a.1 ∈ pool ∧
    ∀ i ∈ se, s.rep i=a → pool.idxOf a.1 ≤ pool.idxOf i.1 := by
  have u := label_iff.mp m
  refine ⟨u.1,u.2,e.ground _ u.1,?_⟩
  intro i v eq
  rw [←eq];exact h i v

theorem Ordered.preserve (h : Ordered pool se s) (d : Space V) :
    Ordered pool se (resolve d pool se s) := by
  unfold resolve
  cases e : collision d pool se s with
  | none => exact h
  | some p =>
    intro i u
    have r := h i u
    have y := (collision_spec e).2.2.2.2
    simp only [absorb]
    split
    · rename_i k;rw [k] at r;exact Nat.le_trans y r
    · exact r

theorem Ordered.steps (h : Ordered pool se s) (d : Space V) (T : Rat) (j : Nat) :
    Ordered pool se (atStep d pool se s T j) := by
  induction j with
  | zero => exact h
  | succ k ih =>
    rw [step_next,tick]
    apply Ordered.preserve
    exact ih

theorem ordered_band (d : Space V) (pool : List V) (se : List (Ball V)) (j : Nat) :
    Ordered pool se (atBand d pool se j) := by
  induction j with
  | zero => exact fun _ _ => Nat.le_refl _
  | succ j ih => exact ih.steps _ _ _

theorem on_order {j : Nat} (v : s ∈ bandList d pool se j) : Ordered pool se s := by
  obtain ⟨⟨k,_,rfl⟩,_⟩ := chosen_iff.mp v
  exact (ordered_band d pool se j).steps _ _ k

theorem chosen_order {g : Graph V} (d : Space V) (e : Basis pool se)
    (loc : Local pool g) {J : Nat} (enough : 77 ≤ J) :
    let q := winner d pool se g J
    Ordered pool se q.1 ∧ Ordered pool se q.2 := by
  obtain ⟨_,_,p⟩ := List.mem_flatMap.mp (at_choice d e loc enough)
  have q := cart_mem.mp p
  exact ⟨on_order q.1,on_order q.2⟩

theorem ordered_seed (d : Space V) (nd : pool.Nodup) {o : V} (root : o ∈ pool)
    (J : Nat) (enough : 77 ≤ J) :
    let q := choosePair d pool o J
    let se := seeds d pool (sparseFactor J)
    Ordered pool se q.1 ∧ Ordered pool se q.2 := by
  have h := (double_actual nd root (w:=fare d) d.symm).1
  have arc : Local pool (edgePlan d pool o) := moves_local root (fun _ t => h.inside _ t)
  exact chosen_order d (basis_seed d _ _) arc enough

theorem Ordered.centers (h : Ordered pool se s) (e : Basis pool se) {o : V}
    (m : a ∈ labelList se s) :
    (house d se s o=some a ∧ center d se s o a=o) ∨
    (house d se s o≠some a ∧ center d se s o a=a.1 ∧
     a ∈ se ∧ s.rep a=a ∧ a.1 ∈ pool ∧
       ∀ i ∈ se, s.rep i=a → pool.idxOf a.1 ≤ pool.idxOf i.1) := by
  unfold center;split
  · exact .inl ⟨by assumption,rfl⟩
  · exact .inr ⟨by assumption,rfl,h.first e m⟩

end OnlineRTSP.Geo
namespace OnlineRTSP.Bit
open Geo Network

def Numbered (J : Nat) :=
  ∀ {k : Nat} (d : Data k),
    let q := choosePair (geometry d) (sites k) none J
    let se := Geo.seeds (geometry d) (sites k) (sparseFactor J)
    Ordered (sites k) se q.1 ∧ Ordered (sites k) se q.2

theorem numbered_geometry :
    ∃ (vm : Machine) (q : Poly), StageGoal layers vm q ∧ Numbered layers := by
  obtain ⟨vm,q,h⟩ := geometry_machine
  exact ⟨vm,q,h,fun {k} d => ordered_seed (geometry d) (unique_sites k) (o:=none)
    (.head _) layers (by decide +kernel)⟩

end OnlineRTSP.Bit
