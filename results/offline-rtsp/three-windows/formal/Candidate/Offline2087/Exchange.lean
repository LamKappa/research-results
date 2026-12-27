import Candidate.Offline2087.History
import Candidate.Offline2087.Pick

/-! Compare the actual graphs as sets of physical edges, not as lists in
the order of purchase. -/
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type} [DecidableEq V] {b : Scene V} {β : Rat}
    {s t z w : State V} {m n : Move V} {i j : Nat} {e f : Edge V}

omit [DecidableEq V] in
theorem proper_size (h : b.Ready) (u : Node b β z)
    (done : Instance.finished z) : z.bought.length+1=b.vs.length := by
  obtain ⟨C,k,t⟩ := u.ok.parts.parts.find b.root
  have all (v : V) : C v=true := by
    by_cases a : C v=true
    · exact a
    · exact False.elim (done (b.root,v) ⟨_,k,by simp [crosses,t,a]⟩)
  have y := u.ok.parts.dense C k
  have x := u.ok.parts.sparse C ⟨b.root,h.full _,t⟩
  have a : volume b.vs C=(b.vs.length:Rat) := by
    simp only [volume,all,Quota.bit,ite_true,sumOn_constant,Rat.mul_one]
  have f : internal z.bought C = (z.bought.length:Rat) := by
    simp only [internal,endsIn,all,Bool.and_self,Quota.bit,ite_true,sumOn_constant,Rat.mul_one]
  have g : internal z.bought C + 1=volume b.vs C := Rat.le_antisymm x y
  apply Rat.natCast_inj.mp
  rw [Rat.natCast_add,Rat.natCast_ofNat,←f,g,a]

theorem full_exchange (h : b.Ready) (z₀ : Node b β z) (w₀ : Node b β w)
    (eq : Sync b.vs z w) : (extra z.bought w.bought).length ≤ 1 := by
  have n := w₀.ok.parts.nodup.filter (fun e => decide (e ∉ z.bought))
  have lost (e : Edge V) (q : e ∈ extra z.bought w.bought) :
      Missing (b.atPrice β) z e := by
    obtain ⟨k,p⟩ := List.mem_filter.mp q
    exact ⟨w₀.cost_eq eq.symm k,of_decide_eq_true p⟩
  change (extra z.bought w.bought).Nodup at n
  cases g : extra z.bought w.bought with
  | nil => exact Nat.zero_le _
  | cons a l =>
    cases l with
    | nil => exact Nat.le_refl _
    | cons c l =>
      rw [g] at n
      have e := Node.unique h z₀ (lost a (by rw [g];exact .head _))
        (lost c (by rw [g];exact .tail _ (.head _)))
      exact False.elim ((List.nodup_cons.mp n).1 (by rw [e];exact .head _))

theorem no_dispute
    (h : Linked (b.atPrice β) s t) (r : Node b β s) (u : Node b β t)
    (a : Tick b β s m) (p : 0 < m.dt)
    (e' : e ∈ t.bought) (cross : openEdge s.groups e) :
    s.bought ⊆ t.bought ∧ Missing (b.atPrice β) s e := by
  have d : Missing (b.atPrice β) s e := by
    refine ⟨u.cost_eq h.aligned.symm e',?_⟩
    intro k
    obtain ⟨C,w,g⟩ := cross
    rw [crosses,r.ok.parts.confined C w e k] at g
    simp at g
  refine ⟨?_,d⟩
  intro f y
  by_cases q : f ∈ t.bought
  · exact q
  have mv : Missing (b.atPrice β) t f := ⟨r.cost_eq h.aligned y,q⟩
  have ne : e≠f := fun z => d.2 (z.symm ▸ y)
  exact False.elim (Safe.internal r.ok a.legal p (h.first _ _ d mv ne) d cross)

theorem same_trees (ready : b.Ready)
    (h : Linked (b.atPrice β) s t) (r : Node b β s) (u : Node b β t)
    (a : Tick b β s m) (p : 0 < m.dt)
    (e' : e ∈ t.bought) (cross : openEdge s.groups e)
    (l : Chain b β z i (m.apply s)) (k : Chain b β w j (n.apply t))
    (eq : Sync b.vs z w) : w.bought.Perm z.bought := by
  obtain ⟨sub,d⟩ := no_dispute h r u a p e' cross
  have incl : t.bought ⊆ w.bought := fun _ m => k.subset.1 (bought_more _ _ m)
  have both : z.bought ⊆ w.bought := by
    intro f q
    by_cases t : f ∈ w.bought
    · exact t
    have miss : Missing (b.atPrice β) w f :=
      ⟨l.endNode.1.cost_eq eq q,t⟩
    have ne : e≠f := fun z => t (z ▸ incl e')
    exact incl (sub (clash_free ready r k.endNode.1 d miss ne))
  have len : w.bought.length=z.bought.length :=
    Nat.add_right_cancel ((proper_size ready k.endNode.1 k.endNode.2).trans
      (proper_size ready l.endNode.1 l.endNode.2).symm)
  exact Offline2087.cover_perm _ _ l.endNode.1.ok.parts.nodup len (fun _ p => both p)

end Offline2087.Growth
