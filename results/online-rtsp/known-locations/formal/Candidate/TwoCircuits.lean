import Candidate.VisitTwo
namespace OnlineRTSP.Excursion
open Network
variable {V : Type} [DecidableEq V] {pool vs marks need later kept rest : List V}
    {d : Space V} {o x y : V} {g h k : Graph V} {a b : Trip V}


def loops (g : Graph V) (o : V) (marks : List V) :=
  let main := trace g.length o g
  let paid := moves o (marks++[o])++main.left
  (pathOf o paid,main.way)

structure Rides (vs need later : List V) (o : V) (pair : List V × List V) : Prop where
  main : later ⊆ o::pair.2
  visits : ∀ x ∈ need, x ∈ o::pair.1 ∨ x ∈ o::pair.2
  safe : pair.1 ⊆ vs
  reserve : pair.2 ⊆ vs

def total (d : Space V) (o : V) (p : List V × List V) := via d o o p.1+via d o o p.2

theorem exact_length (q : Recorded o o g a) (d : Space V) :
    via d o o a.way+sumOn a.left (fare d)=sumOn g (fare d) := by
  rw [via_exact,q.finish,d.diag,Rat.add_zero]
  exact (q.payment (fare d) d.symm).symm

theorem double_ride (d : Space V) (root : o ∈ vs) (sub : marks ⊆ vs)
    (loc : Local vs g) (eq : even g) (rest : Covers later [o] g) (all : Covers need (o::marks) g) :
    let p := loops g o marks
    Rides vs need later o p ∧ marks ⊆ o::p.1 ∧ total d o p ≤ via d o o marks+sumOn g (fare d) := by
  let a := trace g.length o g
  let f := moves o (marks++[o])++a.left
  let b := trace f.length o f
  have q : Recorded o o g a := runs_trace (even_loop _ eq) (Nat.le_refl _)
  have walk : even f := joined_even (circuit_even _ _) q.parity
  have c : Local vs f := local_union (round_local root sub) (remaining_graph q loc)
  have r : Recorded o o f b := runs_trace (even_loop _ walk) (Nat.le_refl _)
  refine ⟨⟨targets_seen q rest,?_,location r c,location q loc⟩,?_,?_⟩
  · intro x m;exact (seen_together q r all x m).symm
  · intro x m
    have step : ConstantOn (touched o b) (moves o (marks++[o])) :=
      fun _ v => stable_visits r _ (List.mem_append_left _ v)
    have j := (unchanged _ step).2 x (List.mem_append_left [o] (.tail o m))
    exact of_decide_eq_true (j.trans (by simp [touched]))
  · have ea := exact_length q d
    have eb := exact_length r d
    have extra : 0 ≤ sumOn b.left (fare d) := nn_sum (fun _ _ => d.pos ..)
    change via d o o b.way+via d o o a.way ≤ _
    unfold f at eb;rw [sum_append] at eb
    change via d o o b.way+sumOn b.left (fare d)=via d o o marks+sumOn a.left (fare d) at eb
    grind

end OnlineRTSP.Excursion
