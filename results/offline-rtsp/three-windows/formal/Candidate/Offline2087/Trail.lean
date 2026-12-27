import Candidate.Offline2087.Prize

/-! A string of anchored excursions is not itself a walk. Two of its
end fragments can always be reattached by at most four actual links. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network
variable {V : Type}

inductive Trail : V → Graph V → V → Prop where
  | nil (x : V) : Trail x [] x
  | step {x y z : V} {l : Graph V} (rest : Trail y l z) : Trail x ((x,y)::l) z

def attached (H : List V) (l : Graph V) :=
  ∀ f : V → Bool, (∀ u ∈ H, f u=true) → ConstantOn f l →
    ∀ e ∈ l, f e.1=true ∧ f e.2=true

structure Excursion (H : List V) (l : Graph V) : Prop where
  rooted : ∃ x ∈ H, Trail x l x

variable {H : List V} {x y z : V} {l m : Graph V}

theorem trail_moves (x : V) (l : List V) : Trail x (moves x l) (endpoint x l) := by
  induction l generalizing x with
  | nil => exact .nil x
  | cons a l ih => exact .step (ih a)

theorem Trail.append (t : Trail x l y) (q : Trail y m z) : Trail x (l++m) z := by
  induction t with
  | nil => exact q
  | step _ ih => exact .step (ih q)

theorem Trail.split (t : Trail x (l++m) z) : ∃ y, Trail x l y ∧ Trail y m z := by
  induction l generalizing x with
  | nil => exact ⟨x,.nil x,t⟩
  | cons p l ih =>
    rw [List.cons_append] at t
    cases t with
    | step tail =>
      obtain ⟨y,r,s⟩ := ih tail
      exact ⟨y,.step r,s⟩

theorem Trail.reaches (t : Trail x l y) (f : V → Bool) (src : f x=true) (c : ConstantOn f l) :
    f y=true ∧ ∀ e ∈ l, f e.1=true ∧ f e.2=true := by
  induction t with
  | nil => exact ⟨src,by simp⟩
  | @step a b z l _ ih =>
    have p : f a=f b := c _ (.head _)
    have t := ih (p.symm.trans src) (fun k m => c k (.tail _ m))
    refine ⟨t.1,fun e m => ?_⟩
    rcases List.mem_cons.mp m with rfl|q
    · exact ⟨src,p.symm.trans src⟩
    · exact t.2 e q

variable [DecidableEq V]

theorem Trail.odd (t : Trail x l y) : parity l x y := by
  intro v
  induction t with
  | nil => simp [Network.odd,endsOdd]
  | @step a b c e _ ih =>
    rw [Network.odd,ih];unfold endsOdd;grind

structure Packed (H : List V) (l : Graph V) : Prop where
  even : Network.even l
  attached : Quota.attached H l

theorem Excursion.packed (e : Excursion H l) : Packed H l := by
  obtain ⟨x,k,t⟩ := e.rooted
  refine ⟨fun v => ?_,fun f m c => (t.reaches f (m x k) c).2⟩
  rw [t.odd v,endsOdd];simp

theorem Packed.perm (h : Packed H l) (p : l.Perm m) : Packed H m := by
  refine ⟨fun v => (odd_perm p v).symm.trans (h.even v),?_⟩
  intro f t q e k
  exact h.attached f t (fun e m => q _ (p.mem_iff.mp m)) e (p.mem_iff.mpr k)

theorem Packed.append (a : Packed H l) (b : Packed H m) : Packed H (l++m) := by
  refine ⟨fun v => by rw [odd_join,a.even,b.even];rfl,?_⟩
  intro f t c e h
  rcases List.mem_append.mp h with u|u
  · exact a.attached f t (fun _ m => c _ (List.mem_append_left _ m)) e u
  · exact b.attached f t (fun _ m => c _ (List.mem_append_right _ m)) e u

def Repairable (H : List V) (l : Graph V) (k : Nat) :=
  ∃ r : Graph V, r.length ≤ k ∧ Packed H (l++r)

theorem Packed.repair (h : Packed H l) (k : Nat) : Repairable H l k :=
  ⟨[],Nat.zero_le _,by rwa [List.append_nil]⟩

theorem Repairable.weaken {k j : Nat} (h : Repairable H l k) (u : k ≤ j) :
    Repairable H l j := by
  obtain ⟨r,n,p⟩ := h
  exact ⟨r,Nat.le_trans n u,p⟩

theorem Repairable.append {k j : Nat} (a : Repairable H l k) (b : Repairable H m j) :
    Repairable H (l++m) (k+j) := by
  obtain ⟨r,h,t⟩ := a
  obtain ⟨s,e,u⟩ := b
  refine ⟨r++s,by rw [List.length_append];exact Nat.add_le_add h e,?_⟩
  apply (t.append u).perm
  rw [List.append_assoc,List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc,← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

theorem Trail.repair {o : V} (h : Trail x l y) (root : o ∈ H) : Repairable H l 2 := by
  have t : Trail o ((o,x)::(l++[(y,o)])) o := .step (h.append (.step (.nil _)))
  have a : Excursion H ([(o,x)] ++ (l++[(y,o)])) := ⟨o,root,t⟩
  refine ⟨[(y,o),(o,x)],Nat.le_refl _,a.packed.perm ?_⟩
  have p : ([(o,x)]++(l++[(y,o)])).Perm ((l++[(y,o)])++[(o,x)]) :=
    List.perm_append_comm
  rw [List.append_assoc l] at p;exact p

def stop (x : Edge V) : Edge V := (x.1,x.1)

theorem Trail.fragment {o : V} {a b c : Graph V} {q : Edge V}
    (h : Trail x (a++(b++q::c)) y) (r : o ∈ H) :
    Repairable H (b++[stop q]) 2 := by
  obtain ⟨u,_,g⟩ := h.split
  obtain ⟨v,t,k⟩ := g.split
  cases k
  exact (t.append (.step (.nil v))).repair r

end Offline2087.Quota
