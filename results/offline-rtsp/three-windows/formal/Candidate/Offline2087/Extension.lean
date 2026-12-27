import Candidate.Offline2087.Undo

/-! The end-to-end one-color extension. An arbitrary payload A is kept
intact, so further colors can treat the entire previous history as one
row. The bound on support is additive in the number of processing steps. -/
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Distribution
open Quota (Side)
variable {V A : Type} [DecidableEq V]

def seed (t : Table A) : Rows A V := Distribution.map (fun a => (a,[])) t
def absentRate (p : V) (r : V → Rat) (x : V) := if x=p then 0 else r x
def source (B : Roots A V) (base : Table A) (v : V) :=
  Distribution.mass base (fun a => B a v)

def build (vs : List V) (o : V) (B : Roots A V) (base : Table A) (h : V → Rat)
    (r : V → Rat) (z : Cap V) : List V → Rows A V
  | [] => seed base
  | p :: l =>
    let d := absentRate p r
    let next := eliminate vs o d p z
    restore vs o B d p z (build vs o B base h d next l) (h p)

structure Request (vs : List V) (o : V) (B : Roots A V) (base : Table A)
    (h r : V → Rat) (z : Cap V) (l : List V) : Prop where
  live : Valid vs o z r
  norm : normalized base
  targets : ∀ v, h v ≤ 1
  unique : l.Nodup
  nonroot : o ∉ l
  order : l.Pairwise (fun u v => h u ≤ h v)
  closed : ∀ x, x ∉ l → source B base x=1 ∨ Avoid x z
  amount : ∀ v ∈ l, h v ≤ source B base v+r v

variable {vs l : List V} {o p : V} {B : Roots A V} {base : Table A}
    {h r : V → Rat} {z : Cap V} {D : Nat}

theorem seed_spec (a : normalized base) (B : Roots A V) (n : ∀ e, 0 ≤ z e) :
    RowsOK B z (seed base) := by
  refine ⟨map_valid a _,?_,?_⟩
  · intro t m;obtain ⟨w,h,rfl⟩ := List.mem_map.mp m;exact .empty
  · intro e;rw [used,seed,map_mass]
    apply Rat.le_trans _ (n e)
    unfold Distribution.mass
    simp only [has,List.not_mem_nil,decide_false,Bool.false_eq_true,ite_false,all_zero]
    exact Rat.le_refl

theorem from_seed {L : Rows A V} (b : Extends B (seed base) L) (v : V) :
    baseMass B L v=source B base v := by
  rw [baseMass,b.prior,old,seed,map_mass,map_mass];rfl

theorem hasBase {L : Rows A V} (b : Extends B (seed base) L) (v : V) :
    source B base v ≤ covered B L v := by
  apply Rat.le_trans _ (b.coverage v)
  rw [covered,seed,map_mass]
  simp only [hits,reached,List.any_nil,Bool.or_false,source]
  exact Rat.le_refl

theorem free (a : Valid vs o z r) (p : V) : Valid vs o z (absentRate p r) := by
  refine ⟨a.full,a.clean,a.nn,a.symmetric,?_⟩
  intro S v k;rw [absentRate];split
  · exact cut_nn a.nn _ _
  · exact a.demand _ _ k

theorem Request.step (a : Request vs o B base h r z (p::l)) :
    Request vs o B base h (absentRate p r) (eliminate vs o (absentRate p r) p z) l := by
  obtain ⟨k,x⟩ := List.nodup_cons.mp a.unique
  have n : p≠o := by have := a.nonroot;grind
  have f := free a.live p
  obtain ⟨v,d⟩ := eliminated f n (by simp [absentRate])
  refine ⟨v,a.norm,a.targets,x,fun m => a.nonroot (.tail _ m),
    (List.pairwise_cons.mp a.order).2,?_,?_⟩
  · intro x m
    by_cases q : x=p
    · subst x;exact .inr d
    · have old := a.closed x (by grind)
      exact old.imp id (preserved f q)
  · intro x m
    rw [absentRate,ite_eq_right (show x≠p by intro u;subst x;contradiction)]
    exact a.amount _ (.tail _ m)

theorem build_ok (a : Request vs o B base h r z l) :
    let L := build vs o B base h r z l
    RowsOK B z L ∧ Extends B (seed base) L ∧ ∀ v ∈ l, h v ≤ covered B L v := by
  induction l generalizing r z with
  | nil => exact ⟨seed_spec a.norm B a.live.nn,Extends.refl ..,by simp⟩
  | cons p l ih =>
    let d := absentRate p r
    let g := Network.complete vs
    let after := build vs o B base h d (eliminate vs o d p z) l
    let x := undo vs o B d p z after g
    obtain ⟨v,k,m⟩ := ih a.step
    obtain ⟨good,q⟩ := undo_spec (free a.live p) p g v
    have carry : Extends B (seed base) x := k.trans q
    obtain ⟨ok,n,_⟩ := leaves_ok good p (h p) vs
    refine ⟨ok,carry.trans n,?_⟩
    intro v mem
    rcases List.mem_cons.mp mem with eq|t
    · subst v
      apply covered_leaf good a.live (by have := a.nonroot;grind)
      · rw [from_seed carry]
        exact a.amount _ (.head _)
      · intro u e price
        by_cases a₀ : u ∈ l
        · have g' := (List.pairwise_cons.mp a.order).1 u a₀
          exact Rat.le_trans g' (Rat.le_trans (m u a₀) (q.coverage u))
        · rcases a.closed u (by grind) with t|t
          · exact Rat.le_trans (a.targets p) (Rat.le_trans (by rw [t];exact Rat.le_refl)
              (hasBase carry u))
          · have f := t.outgoing p (Ne.symm e)
            grind
    · exact Rat.le_trans (m v t) (Rat.le_trans (q.coverage v) (n.coverage v))

theorem build_length (vs : List V) (o : V) (B : Roots A V) (base : Table A)
    (h r : V → Rat) (z : Cap V) (l : List V) :
    (build vs o B base h r z l).length ≤
      base.length+l.length*((Network.complete vs).length+vs.length) := by
  induction l generalizing r z with
  | nil => simp [build,seed,Distribution.map]
  | cons p l ih =>
    rw [build,List.length_cons,Nat.succ_mul]
    apply Nat.le_trans (restore_length ..)
    have e := ih (absentRate p r) (eliminate vs o (absentRate p r) p z)
    omega

theorem build_fine (a : Valid vs o z r) (f : fine D base)
    (x : lattice D z) (u : ∀ v, IntegralAt D (r v)) (v : ∀ i, IntegralAt D (h i))
    (l : List V) (B : Roots A V) (n : o ∉ l) :
    fine D (build vs o B base h r z l) := by
  induction l generalizing r z with
  | nil =>
    intro m k;obtain ⟨t,w,rfl⟩ := List.mem_map.mp k;exact f _ w
  | cons p l ih =>
    have q (v) : IntegralAt D (absentRate p r v) := by
      unfold absentRate;split
      · exact IntegralAt.zero D
      · exact u _
    have g := free a p
    have t := (scan_ok g p (Network.complete vs)).1
    have c := (scan_state g x q p (Network.complete vs)).1
    rw [build]
    exact restore_fine g p B (ih t c q (fun m => n (.tail _ m))) x q (v p)
end Offline2087.Split
