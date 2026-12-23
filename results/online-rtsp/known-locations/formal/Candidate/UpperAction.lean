import Candidate.Consent
namespace OnlineRTSP.Deterministic
variable {V : Type} {r : Request} {o : List Nat} {x : Nat} {i j : Index}
  {k n d : Nat} {t : Ticket} {a : Action} {v : Rat} {w : Bool}

theorem high_covered (w : Bool) (n : Nat) : Covers (highTable w n) true := by
  unfold highTable
  split
  · exact end_old
  · split
    · exact end_slim
    · exact end_main w

theorem after_in_range (small : Slim r) (path : Reachable r.menu.ask o)
    (z : k∈o) : k<4 := by have := path.2 k z;have := small.1;omega

theorem upper_law (small : Slim r) (path : Reachable r.menu.ask o)
    (k : 13<kind x) (v : allowedTag r o x=true)
    (m : a∈(upperTicket r x).actions) : Lawful r o a := by
  obtain ⟨positive,yes,_⟩ := upper_facts k v
  simp only [allowedTag,show ¬kind x < 3 by omega,show kind x ≠ 3 by omega,
    show kind x ≠ 4 by omega,show kind x ≠ 5 by omega,show kind x ≠ 6 by omega,
    show ¬kind x ≤ 9 by omega,show ¬kind x ≤ 13 by omega,ite_false,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] at v
  have card := v.1.1.2
  have share : LegalRate (quota x) := ⟨f3 x,card,rfl⟩
  have eq := ix_ok (after_in_range small path yes)
  have ok : (ix (f0 x)).val∈o := by rwa [eq]
  unfold upperTicket at m
  dsimp only at m
  split at m
  · obtain rfl := List.mem_singleton.mp m
    exact ⟨ok,share,quota_pos positive⟩
  split at m
  · obtain rfl := List.mem_singleton.mp m
    refine ⟨ok,.inl rfl,share,quota_pos positive,?_⟩
    split
    · exact ⟨end_slim,by simp [priceTables]⟩
    · exact ⟨end_main _,main_legal _⟩
  · rename_i ordinary noStamp
    obtain rfl := List.mem_singleton.mp m
    refine ⟨ok,?_,share,quota_pos positive,high_covered ..,high_legal ..⟩
    by_cases far : 18 ≤ (if 25≤kind x then kind x-11 else kind x)
    · rw [ite_eq_left far]
      have later : orderedLater o (f0 x) (f1 x)=true := by
        by_cases z : 25≤kind x
        · rw [ite_eq_left z] at far;grind
        · rw [ite_eq_right z] at far;grind
      obtain ⟨hit,lt⟩ := Bool.and_eq_true_iff.mp later
      have j := List.contains_iff_mem.mp hit
      apply Or.inr
      rw [eq,ix_ok (after_in_range small path j)]
      exact ⟨j,of_decide_eq_true lt⟩
    · rw [ite_eq_right far];exact .inl rfl

end OnlineRTSP.Deterministic

