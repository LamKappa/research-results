import Candidate.Offline2087.Move
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment

variable {V : Type} {vs : List V} {a : Parts V} {C X Y : Side V} {g : Graph V}

theorem selected_only (full : ∀ v, v ∈ vs) (h : Partition a) (k : C ∈ a)
    (f : Side V → Bool) :
    (a.filter f).any (fun D => inside vs D C)=f C := by
  apply Bool.eq_iff_iff.mpr;rw [List.any_eq_true]
  constructor
  · rintro ⟨D,m,p⟩
    obtain ⟨w,e⟩ := List.mem_filter.mp m
    obtain ⟨v,b⟩ := h.nonempty _ w
    have u := (inside_full full _ _).mp p v b
    have q := h.eq w k b u
    rw [←q];exact e
  · intro t
    exact ⟨_,List.mem_filter.mpr ⟨k,t⟩,(inside_full full C C).mpr (fun _ e => e)⟩

theorem merge_balance {i : Instance V} {s : State V} (full : ∀ v, v ∈ i.vs)
    (c : compatible s.dual X) (sep : disjoint X Y) :
    i.bank s (join X Y)=i.bank s X+i.bank s Y := by
  have sub : contained X (join X Y) := fun v h => by simp [join,h]
  have eq : except (join X Y) X=Y := by
    funext v;unfold except join;cases e : X v <;> cases f : Y v <;> try rfl
    have z := sep v e;rw [f] at z;contradiction
  unfold Instance.bank
  rw [outside_sum full X _ c sub,outside_cost i.vs i.p sub,eq];grind

namespace Move
variable {i : Instance V} {m : Move V} {s : State V}

theorem bank (leg : m.Legal s i) (a : i.Input) (t : i.Accurate s) (k : C ∈ s.groups) :
    i.bank (m.apply s) C=i.bank s C-(if m.burn C then m.dt else 0) := by
  have q := (leg.stepBudget a t).2.2 C k
  rw [active,selected_only a.full t.parts.parts k m.burn] at q
  unfold Instance.bank;rw [q];grind

theorem merge_sum (leg : m.Legal s i) (a : i.Input) (t : i.Accurate s)
    {e : Edge V} {l : Parts V} (p : Merge s.groups e X Y l) :
    i.bank (m.apply s) (join X Y) = i.bank (m.apply s) X + i.bank (m.apply s) Y :=
  merge_balance a.full ((leg.stepBudget a t).2.1 _ p.pair.1) (p.separate t.parts.parts)

theorem bank_nn (a : i.Accurate s) (n : C i.root=false) : 0 ≤ i.bank s C := by
  have := a.dual.localBound C n;unfold Instance.bank;grind

theorem asleep (t : i.Accurate s) (n : i.burning s C=false) : i.bank s C=0 := by
  have k : C i.root=false := by unfold Instance.burning at n;grind
  have := bank_nn t k;unfold Instance.burning at n;grind

theorem ordinary (a : i.Input) (t : i.Accurate s) :
    Legal ⟨i.burning s,(i.winner s).1,i.dt s⟩ s i := by
  refine ⟨Instance.duration t,fun _ h => Instance.sleep_now t h,fun _ h k => Instance.next_sleep h k,?_,?_,?_⟩
  · intro e
    have u := Instance.price_safe a t e
    rw [Instance.new_load] at u;exact u
  · intro e p
    change (i.winner s).1=some e at p
    have u := (Instance.buy p).2
    rw [Instance.new_load] at u
    refine ⟨?_,u⟩
    rcases Instance.winner_event i s with ⟨k,h,q,_⟩|⟨q,_⟩
    · rw [p] at q;obtain rfl := Option.some.inj q;exact h
    · rw [p] at q;contradiction
  · intro p q
    change (i.winner s).1=none at p
    change 0<i.dt s at q
    rcases Instance.winner_event i s with ⟨k,_,f,_⟩|⟨_,⟨_,h⟩|b⟩
    · rw [p] at f;contradiction
    · rw [h] at q;grind
    · exact b

theorem ordinary_state (i : Instance V) (s : State V) :
    Move.apply ⟨i.burning s,(i.winner s).1,i.dt s⟩ s=i.step s := by
  unfold Move.apply groups bought Instance.step
  dsimp only;cases (i.winner s).1 <;> rfl

end Move
end Offline2087.Growth
