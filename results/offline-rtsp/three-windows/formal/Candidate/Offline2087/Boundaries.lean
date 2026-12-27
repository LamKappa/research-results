import Candidate.Offline2087.Antichain
import Candidate.Offline2087.Simultaneous
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} {g : Routes C V} {l : List (Side V)} {T S : Side V}
    {e : C × Edge V} {q : Nat}
theorem any_count {A B : Type} (g : List A) (l : List B) (test : A → B → Bool)
    (p : A → Bool) (h : ∀ e∈g, p e=true → ∃ v∈l, test e v=true)
    (k : ∀ v∈l, (g.filter (fun e => test e v)).length≤q) :
    (g.filter p).length≤l.length*q := by
  induction l generalizing p with
  | nil =>
    have z : g.filter p=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a m;obtain ⟨x,y⟩ := List.mem_filter.mp m
      obtain ⟨_,m,_⟩ := h a x y;contradiction
    rw [z];exact Nat.zero_le _
  | cons v l ih =>
    let u := fun a => !(test a v)
    let r := fun a => u a && p a
    have b := k v (.head _)
    have t : (g.filter r).length≤l.length*q := by
      apply ih _ _ (fun v m => k _ (.tail _ m))
      intro e m f
      have z : p e=true ∧ u e=true := by simpa only [r,Bool.and_eq_true,and_comm] using f
      obtain ⟨x,y,j⟩ := h e m z.1
      rcases List.mem_cons.mp y with rfl|s
      · unfold u at z;grind
      · exact ⟨x,s,j⟩
    have a := (List.filter_append_perm (fun e => test e v) (g.filter p)).length_eq
    rw [List.length_append] at a
    have h₁ : ((g.filter p).filter (fun e => test e v)).length ≤
        (g.filter (fun e => test e v)).length :=
      (List.Sublist.filter _ List.filter_sublist).length_le
    have e : g.filter r=(g.filter p).filter (fun e => !(test e v)) := by
      rw [List.filter_filter]
    rw [e] at t
    rw [List.length_cons,Nat.succ_mul];omega

theorem crosses_rest (m : Rent.crosses (rest T l) e.2=true) :
    ∃ s∈T::l, Rent.crosses s e.2=true := by
  apply Classical.byContradiction
  intro no
  have f (s) (k : s∈T::l) : s e.2.1=s e.2.2 := by
    have t := fun p => no ⟨s,k,p⟩
    unfold Rent.crosses at t
    cases a : s e.2.1 <;> cases b : s e.2.2 <;> first | rfl | simp [a,b] at t
  have a : rest T l e.2.1=rest T l e.2.2 := by
    apply Bool.eq_iff_iff.mpr;rw [rest_iff,rest_iff,f T (.head _)]
    constructor <;> rintro ⟨u,v⟩ <;> refine ⟨u,?_⟩ <;> intro p k <;>
      first | rw [←f p (.tail _ k)];exact v _ k | rw [f p (.tail _ k)];exact v _ k
  simp [Rent.crosses,a] at m

theorem rest_budget (k : (hits g T).length≤q) (h : ∀ x∈l, (hits g x).length≤q) :
    (hits g (rest T l)).length≤(l.length+1)*q := by
  apply any_count g (T::l) (fun e s => Rent.crosses s e.2)
    (fun e => Rent.crosses (rest T l) e.2) (fun _ _ u => crosses_rest u)
  intro s m;rcases List.mem_cons.mp m with rfl|v
  · exact k
  · exact h s v

theorem cross_budget (h : ∀ x∈l, (hits g x).length≤q) :
    (exterior g T (rest T l::l)).length≤l.length*q := by
  rw [exterior,inner,List.filter_filter]
  apply any_count g l (fun e s => Rent.crosses s e.2) _ _ h
  intro e _ m
  simp only [Bool.and_eq_true,internal,outside,List.any_eq_true] at m
  obtain ⟨⟨s,k,u⟩,a,b⟩ := m
  rcases List.mem_cons.mp k with rfl|v
  · obtain ⟨s,d,c⟩ := crosses_rest u
    rcases List.mem_cons.mp d with rfl|v
    · simp [Rent.crosses,a,b] at c
    · exact ⟨s,v,c⟩
  · exact ⟨s,v,u⟩
end Offline2087.Blocks
