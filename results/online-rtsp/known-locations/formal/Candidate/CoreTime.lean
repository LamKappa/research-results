import Candidate.BitProject
namespace OnlineRTSP.Bit
open Stack

variable {k : Nat} {p : Policy k}

def CoreProgram (p : Policy k) : Prop :=
  ∀ {I : Type} {n : I → Nat} {s : I → Expr} {m : I → Nat}
    {d : ∀ i, Data (m i)} {r : ∀ i, Calendar (m i)} (seed : I → Seed k),
    Access n s m d r → Unary n s n → Ready n s (fun i => (seed i).val) →
    (∀ i, 0 < m i) → (∀ i, Strict (d i)) → (∀ i, ZeroWork (d i)) → (∀ i, Valid (r i)) →
    Script n s (fun i => p (d i) (seed i) (r i))

variable {I : Type} {n : I → Nat} {s : I → Expr} {m : I → Nat}
    {d : ∀ i, Data (m i)} {r : ∀ i, Calendar (m i)} {seed : I → Seed k}

theorem CoreProgram.empty (prog : CoreProgram p)
    (input : Access n s m d r) (len : Unary n s n) (bits : Ready n s (fun i => (seed i).val))
    (strict : ∀ i, Strict (d i)) (zero : ∀ i, ZeroWork (d i)) (valid : ∀ i, Valid (r i)) :
    Script n s (fun i => nonemptyOr p (d i) (seed i) (r i)) := by
  change Ready n s (fun i => entries (nonemptyOr p (d i) (seed i) (r i)))
  apply input.dim.value.zero.choose
  · let J := {i // decide (m i=0)=false}
    let f : J → I := Subtype.val
    have t := prog (fun j => seed (f j)) (input.reindex f) (len.reindex f)
      (bits.reindex f) (fun j => Nat.pos_of_ne_zero (of_decide_eq_false j.property))
      (fun j => strict _) (fun j => zero _) (fun j => valid _)
    exact t.values.same (fun j => by
      have h : m j.val ≠ 0 := of_decide_eq_false j.property
      simp [nonemptyOr,h,f])
  · exact ((bits.reindex Subtype.val).nil _).same (fun j => by
      have h : m j.val=0 := of_decide_eq_true j.property
      simp only [nonemptyOr,h,ite_true,trivialOn,entries,List.map_nil])

theorem CoreProgram.merge (prog : CoreProgram p)
    (input : Access n s m d r) (len : Unary n s n) (bits : Ready n s (fun i => (seed i).val))
    (valid : ∀ i, Valid (r i)) :
    Script n s (fun i => mergePolicy p (d i) (seed i) (r i)) := by
  have c := prog.empty (input.reduce valid) len bits
    (fun _ => reduced_strict _) (fun _ _ => rfl)
    (fun i => grouped_nonnegative _ (valid i))
  exact input.merge valid c

theorem CoreProgram.full (prog : CoreProgram p)
    (input : Access n s m d r) (len : Unary n s n) (bits : Ready n s (fun i => (seed i).val))
    (valid : ∀ i, Valid (r i)) :
    Script n s (fun i => normalized p (d i) (seed i) (r i)) :=
  input.project (prog.merge input.shadow len bits (fun i => shifted_nonneg _ (valid i)))

theorem CoreProgram.public (prog : CoreProgram p) : CompletePlan (normalized p) :=
  (prog.full (Access.initial k) (Ready.unary (read k)) (seed:=Query.seed) (seedValue k)
    (fun u => dummy_valid u.valid u.wakeup.time)).values

theorem CoreProgram.emits (prog : CoreProgram p) :
    ∃ vm q, Implements vm (normalized p) q :=
  (program_commands prog.public).realize

theorem conclude_D {p : Policy 0} (correct : CoreD p) (program : CoreProgram p) :
    DeterministicTheorem := ready_D correct program.public

theorem conclude_R {p : Policy 256} (correct : CoreR p) (program : CoreProgram p) :
    RandomizedTheorem := ready_R correct program.public

end OnlineRTSP.Bit
