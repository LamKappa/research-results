import Candidate.Offline2087.Exhaust
import Candidate.Offline2087.Rank

/-! Directed first discovery. The old roots are immutable. An expansion
does not simply overwrite a parent: after replacing a shortcut by two
genuine arcs it searches again from all old roots. -/
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Quota
open OnlineRTSP.Bit (repeatN)
variable {V : Type} [DecidableEq V]

def reached (r : Side V) (g : Graph V) (x : V) :=
  r x || g.any (fun e => decide (e.2=x))
inductive Branch (r : Side V) : Graph V → Prop where
  | empty : Branch r []
  | grow {l : Graph V} {e : Edge V} (old : Branch r l)
      (parent : reached r l e.1=true) (child : reached r l e.2=false) :
      Branch r (e::l)

def plugs (r : Side V) (g : Graph V) (e : Edge V) :=
  reached r g e.1 && !(reached r g e.2)

def next (r : Side V) (es g : Graph V) :=
  match es.find? (plugs r g) with
  | none => g
  | some e => e::g
def graft (r : Side V) (es : Graph V) :=
  repeatN (next r es) [] es.length

variable {r : Side V} {es l g : Graph V} {e : Edge V} {x : V}
theorem reach_iff : reached r g x=true ↔ r x=true ∨ ∃ i ∈ g, i.2=x := by
  simp only [reached,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq]

theorem root_hit (r : Side V) (g : Graph V) {x : V} (k : r x=true) :
    reached r g x=true := reach_iff.mpr (.inl k)
theorem head_hit (r : Side V) {e : Edge V} {g : Graph V} (m : e ∈ g) :
    reached r g e.2=true := reach_iff.mpr (.inr ⟨e,m,rfl⟩)

theorem larger (r : Side V) {g h : Graph V} (k : g ⊆ h) {x : V}
    (m : reached r g x=true) : reached r h x=true := by
  rw [reach_iff] at m ⊢
  rcases m with u|⟨i,p,z⟩
  · exact .inl u
  · exact .inr ⟨i,k p,z⟩

theorem Branch.unique (h : Branch r g) : (g.map Prod.snd).Nodup := by
  induction h with
  | empty => exact List.nodup_nil
  | @grow l e _ _ child ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro t
    obtain ⟨i,m,b⟩ := List.mem_map.mp t
    have z := head_hit r m;rw [b,child] at z;contradiction

theorem Branch.clean (h : Branch r g) : g.Nodup :=
  (List.pairwise_map.mp h.unique).imp (fun ne eq => ne (congrArg Prod.snd eq))

theorem Branch.ends (h : Branch r g) (m : e ∈ g) :
    reached r g e.1=true ∧ reached r g e.2=true ∧ r e.2=false := by
  refine ⟨?_,head_hit r m,?_⟩
  · induction h with
    | empty => contradiction
    | grow _ p _ ih =>
      apply larger r (fun _ m => .tail _ m)
      rcases List.mem_cons.mp m with rfl|t
      · exact p
      · exact ih t
  · induction h with
    | empty => contradiction
    | grow _ _ c ih =>
      rcases List.mem_cons.mp m with rfl|t
      · unfold reached at c;grind
      · exact ih t

def closed (S : Side V) (g : Graph V) := ∀ e ∈ g, S e.1=true → S e.2=true

theorem Branch.arise (h : Branch r g) {S : Side V}
    (base : ∀ v, r v=true → S v=true) (path : closed S g)
    (m : reached r g x=true) : S x=true := by
  induction h generalizing x with
  | empty => exact base _ (by simpa [reached] using m)
  | @grow l e _ p _ ih =>
    have on : closed S l := fun v a => path v (.tail _ a)
    rcases reach_iff.mp m with u|⟨i,v,w⟩
    · exact base _ u
    rcases List.mem_cons.mp v with eq|k
    · subst i;rw [←w];exact path _ (.head _) (ih on p)
    · exact ih on (reach_iff.mpr (.inr ⟨_,k,w⟩))

theorem next_progress (h : Branch r g) (m : g ⊆ es) :
    Branch r (next r es g) ∧ next r es g ⊆ es ∧
    ((next r es g=g ∧ closed (reached r g) es) ∨ g.length+1=(next r es g).length) := by
  unfold next
  cases k : es.find? (plugs r g) with
  | none =>
    exact ⟨h,m,.inl ⟨rfl,fun e u p => by
      have z := List.find?_eq_none.mp k e u
      unfold plugs at z;grind⟩⟩
  | some e =>
    have w := List.find?_some k
    unfold plugs at w
    exact ⟨.grow h (by grind) (by grind),List.cons_subset.mpr ⟨List.mem_of_find?_eq_some k,m⟩,
      .inr rfl⟩

theorem graft_spec (r : Side V) (es : Graph V) :
    Branch r (graft r es) ∧ graft r es ⊆ es ∧ closed (reached r (graft r es)) es := by
  have step (k : Nat) :
      let a := repeatN (next r es) [] k
      Branch r a ∧ a ⊆ es ∧ (k ≤ a.length ∨ closed (reached r a) es) := by
    induction k with
    | zero => exact ⟨.empty,(fun _ h => False.elim (by contradiction)),.inl (Nat.le_refl _)⟩
    | succ n ih =>
      let a := repeatN (next r es) [] n
      obtain ⟨c,p,t⟩ := ih
      obtain ⟨d,q,j⟩ := next_progress c p
      refine ⟨d,q,?_⟩
      rcases j with ⟨e,m⟩|z
      · rw [repeatN,e];exact .inr m
      rcases t with h|h
      · exact .inl (Nat.le_trans (Nat.succ_le_succ h) (Nat.le_of_eq z))
      · have f : es.find? (plugs r a)=none := by
          apply List.find?_eq_none.mpr;intro e v
          have := h e v
          unfold plugs;grind
        change a.length+1=(next r es a).length at z
        rw [next,f] at z
        change a.length+1=a.length at z
        omega
  obtain ⟨a,m,k⟩ := step es.length
  refine ⟨a,m,?_⟩
  rcases k with h|k
  · obtain ⟨n,p,t⟩ := next_progress a m
    rcases t with ⟨_,u⟩|u
    · exact u
    · have l := sum_subset (w:=fun _ => 1) n.clean p (fun _ _ => by grind)
      rw [sumOn_constant,sumOn_constant,Rat.mul_one,Rat.mul_one] at l
      have x := Rat.natCast_le_natCast.mp l
      omega
  · exact k

end Offline2087.Split
