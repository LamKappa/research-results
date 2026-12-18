import RP.SF18.Calendar
namespace RSF
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Clock

theorem push (hi : Era.Sound g r)
    (hc : Clock g (insert i r.old) (r.cmp ∪ L) h r.finish Y T) :
    Clock g r.old r.cmp (.tick i r.len h) r.start (Era.groupCharge g r+Y) (insert r T) := by
  have hp (q) (hq : q ∈ T) : r.Before q := by
    obtain ⟨h1,h2,h3⟩ := hc.origin _ hq
    exact ⟨h1,(subset_insert _ _).trans h2,subset_union_left.trans h3⟩
  have lt (q) (hq : q ∈ T) := (hp q hq).1.trans_lt q.positive
  have rn : r ∉ T := fun hr => (lt _ hr).false
  constructor
  · intro q hq
    rcases mem_insert.mp hq with he|he
    · rw [he]; exact hi
    exact hc.sound q he
  · intro q hq
    rcases mem_insert.mp hq with he|he
    · rw [he]; exact ⟨le_rfl,Subset.refl _,Subset.refl _⟩
    · have hk := hp _ he
      exact ⟨r.positive.le.trans hk.1,hk.2⟩
  · intro q hq v hv hle
    rcases mem_insert.mp hq with he|he <;> rcases mem_insert.mp hv with h'|h'
    · exact .inl (he.trans h'.symm)
    · exact .inr (he.symm ▸ hp _ h')
    · rw [h'] at hle
      exact False.elim ((lt _ he).not_ge hle)
    · exact hc.ordered q he v h' hle
  · intro q hq
    rw [History.before]
    rcases mem_insert.mp hq with he|he
    · simp [he,Era.finish]
    · rw [ite_eq_left (show r.start+r.len<q.finish from lt _ he)]; exact hc.before q he
  · intro q hq
    rw [filter_insert]
    rcases mem_insert.mp hq with he|he
    · have h1 : T.filter (fun z => z.finish ≤ r.finish) = ∅ := by
        apply eq_empty_of_forall_notMem
        exact fun _ hh => (lt _ (mem_filter.mp hh).1).not_ge (mem_filter.mp hh).2
      rw [he,ite_eq_left le_rfl,h1]; simp [Era.finish]
    · have hn : r ∉ T.filter (fun z => z.finish ≤ q.finish) := fun h => rn (mem_filter.mp h).1
      rw [ite_eq_left (lt _ he).le,sum_insert hn,← add_assoc]
      exact hc.balance q he
  · intro f
    rw [Net.records,List.map_append,List.sum_append,Era.batch_eq,sum_insert rn]
    exact congrArg (_ + ·) (hc.account f)
  · rw [sum_insert rn,hc.bill]

theorem build (hg : g.Groups P h S p Z K Y) (s : ℚ) :
    ∃ T, Clock g P Z h s Y T := by
  induction hg generalizing s with
  | done => exact ⟨_,nil _ _ _ _⟩
  | @step P i t h S B p Z L K Y ht h1 _ hz hp _ _ _ ih =>
    obtain ⟨T,hT⟩ := ih (s+t)
    rcases ht.eq_or_lt with he|he
    · subst t; rw [mul_zero,zero_mul,zero_add]
      exact ⟨T,zero hT⟩
    · let r : Era V E := ⟨P,Z,S,s,t,he⟩
      exact ⟨_,push (r:=r) ⟨h1,hz,hp⟩ hT⟩

theorem nested (hc : Clock g P Z h s Y T) (hr : r ∈ T) (hq : q ∈ T)
    (he : r.finish ≤ q.finish) : r.old ⊆ q.old ∧ r.cmp ⊆ q.cmp := by
  rcases hc.ordered _ hr _ hq he with he'|hb
  · subst q; exact ⟨Subset.refl _,Subset.refl _⟩
  · exact hb.2

end Clock
end
end RSF

