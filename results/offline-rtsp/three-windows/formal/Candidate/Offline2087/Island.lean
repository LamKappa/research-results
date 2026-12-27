import Candidate.Offline2087.PanelInput
import Candidate.Offline2087.Routes
/-! A component is computed by ordinary undirected reachability. -/
namespace Offline2087.Island
open OnlineRTSP OnlineRTSP.Network Quota
variable {V : Type} {g : Graph V} {x y z : V} {S : V → Bool}

def Linked (g : Graph V) (x y : V) := ∀ S : V → Bool, ConstantOn S g → S x=S y

theorem together (m : (x,y) ∈ g) : Linked g x y := fun _ h => h (x,y) m
theorem joined {e : Edge V} (m : e ∈ g) : Linked g e.1 e.2 := fun _ h => h e m
theorem Linked.refl (g : Graph V) (x : V) : Linked g x x := fun _ _ => rfl
theorem Linked.symm (p : Linked g x y) : Linked g y x := fun S k => (p S k).symm
theorem Linked.trans (p : Linked g x y) (r : Linked g y z) : Linked g x z :=
  fun S k => (p S k).trans (r S k)
theorem Linked.more {f : Graph V} (p : Linked g x y) (sub : g ⊆ f) :
    Linked f x y := fun S k => p S (fun _ m => k _ (sub m))

variable [DecidableEq V]
def symm (g : Graph V) := g++g.map Channel.rev
def side (g : Graph V) (x : V) := Channel.below (symm g) x

theorem same (g : Graph V) (x : V) : ConstantOn (side g x) g := by
  intro e m
  have h : (e.1,e.2) ∈ symm g := List.mem_append_left _ m
  have k : (e.2,e.1) ∈ symm g :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  exact Bool.eq_iff_iff.mpr ⟨Channel.going h x,Channel.going k x⟩

theorem self (g : Graph V) (x : V) : side g x x=true := Channel.here ..

theorem iff_link : side g x y=true ↔ Linked g x y := by
  refine ⟨?_,fun h => (h _ (same _ _)).symm.trans (self ..)⟩
  intro u S t
  let f := fun v => decide (S x=S v)
  have h : Split.closed f (symm g) := by
    intro e m v
    have k : S e.1=S e.2 := by
      rcases List.mem_append.mp m with p|p
      · exact t _ p
      obtain ⟨q,n,rfl⟩ := List.mem_map.mp p
      exact (t _ n).symm
    exact decide_eq_true ((of_decide_eq_true v).trans k)
  exact of_decide_eq_true (Channel.close_down f (decide_eq_true rfl) h u)

theorem const (p : Linked g x y) : side g x=side g y := by
  funext v
  apply Bool.eq_iff_iff.mpr;rw [iff_link,iff_link]
  exact ⟨p.symm.trans,p.trans⟩

omit [DecidableEq V] in
theorem Linked.transport (p : Linked g x y) {f : V → Bool}
    (k : ConstantOn f g) (t : f x=true) {S : V → Bool}
    (m : ConstantOn S (g.filter (fun e => f e.1))) :
    S x=S y := by
  have a : f y=true := (p f k).symm.trans t
  have u := p (fun v => f v && S v) (by
    intro e h
    dsimp only
    have q := k e h
    by_cases l : f e.1=true
    · have w := m e (List.mem_filter.mpr ⟨h,l⟩)
      rw [q,w]
    · rw [←q];simp [l])
  simpa only [a,t,Bool.true_and] using u

def part (g : Graph V) (b : V → Bool) := g.filter fun e => b e.1

omit [DecidableEq V] in
theorem part_mono (g : Graph V) (b : V → Bool) : part g b ⊆ g := fun _ m => (List.mem_filter.mp m).1

omit [DecidableEq V] in
theorem part_vertex {b : V → Bool} (k : ConstantOn b g) (m : x ∈ vertices (part g b)) :
    b x=true := by
  obtain ⟨e,u,d⟩ := (vertex_iff ..).mp m
  obtain ⟨r,h⟩ := List.mem_filter.mp u
  rcases d with rfl|rfl
  · exact h
  · exact (k _ r).symm.trans h

theorem part_parity {b : V → Bool} (k : ConstantOn b g) (v : V) :
    Network.odd v (part g b) = if b v then Network.odd v g else false := by
  induction g with
  | nil => simp [part,Network.odd]
  | cons e l ih =>
    have q := k _ (.head _)
    have z := ih (fun _ m => k _ (.tail _ m))
    have n : b v≠b e.1 → endsOdd v e.1 e.2=false := by
      intro a
      have f : v≠e.1 := by grind
      have s : v≠e.2 := by grind
      rw [endsOdd,beq_eq_false_iff_ne.mpr f,beq_eq_false_iff_ne.mpr s];rfl
    unfold part at z ⊢
    rw [List.filter_cons,Network.odd]
    by_cases h : b v=b e.1
    · rw [h] at z ⊢
      cases r : b e.1 <;> simp [Network.odd,z,r]
    · rw [n h];split <;> simp [Network.odd,n h,z] <;> grind

theorem part_even {b : V → Bool} (k : ConstantOn b g) (h : Network.even g) :
    Network.even (part g b) := by
  intro v;rw [part_parity k,h];simp

theorem contact {b : V → Bool} (k : ConstantOn b g) (p : b x=true)
    (t : Linked g x y) (n : x≠y) : x ∈ vertices (part g b) := by
  by_cases m : x ∈ vertices (part g b)
  · exact m
  have u : ConstantOn (fun v => decide (v=x)) (part g b) := by
    intro e v
    have a : e.1≠x := fun q => m (q ▸ (endpoints _ e v).1)
    have c : e.2≠x := fun q => m (q ▸ (endpoints _ e v).2)
    simp [a,c]
  have r := t.transport k p u
  simp [Ne.symm n] at r
end Offline2087.Island
