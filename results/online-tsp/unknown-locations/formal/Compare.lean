import Gadget
namespace UnknownLocations.Reverse
open Lift

variable {A B C : List Job} {k q i : Nat} {δ t H : Rat} {X l : List Mark}

theorem redistribute {α β : Type} (a : List α) (f g : α → List β) :
    (a.flatMap (fun x => f x ++ g x)).Perm (a.flatMap f ++ a.flatMap g) := by
  induction a with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons]
    apply (ih.append_left _).trans
    simp only [List.append_assoc]
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁:=g x) (l₂:=xs.flatMap f)).append_right
      (xs.flatMap g)).append_left (f x)

theorem perm_blocks {α β : Type} {a b : List α} (p : a.Perm b) (f : α → List β) :
    (a.flatMap f).Perm (b.flatMap f) := by
  induction p with
  | nil => exact .refl _
  | cons x _ ih => exact ih.append_left _
  | swap x y l =>
    simp only [List.flatMap_cons,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ h k => exact h.trans k

def segment (i : Nat) (b : Bool) (a : List Job) : List Mark :=
  a.flatMap fun x => [⟨i,x,false⟩] ++ if b then [⟨i,x,true⟩] else []

def blocks (l : List Nat) (b : Bool) (a : List Job) :=
  l.flatMap fun i => segment i b a

theorem seg_old (a : List Job) (i : Nat) :
    segment i false a = a.map (fun x => ⟨i,x,false⟩) := by
  induction a with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons (Mark.mk i x false)) ih

theorem seg_new (a : List Job) (i : Nat) :
    (segment i true a).Perm
      (a.map (fun x => ⟨i,x,false⟩) ++ a.map (fun x => ⟨i,x,true⟩)) := by
  have e (b) : a.flatMap (fun x => [Mark.mk i x b]) = a.map (fun x => ⟨i,x,b⟩) := by
    induction a <;> simp_all
  rw [←e,←e]
  exact redistribute a _ _

theorem old_blocks (l : List Nat) (p : B.Perm A) :
    (blocks l false B).Perm (copies A l false) := by
  induction l with
  | nil => exact .refl _
  | cons i l ih =>
    rw [blocks,List.flatMap_cons,seg_old,copies,List.flatMap_cons]
    exact (p.map _).append ih

theorem new_blocks (l : List Nat) (p : B.Perm A) :
    (blocks l true B).Perm (copies A l false ++ copies A l true) := by
  have h : (blocks l true B).Perm
      (l.flatMap fun i => A.map (fun x => Mark.mk i x false) ++ A.map (fun x => Mark.mk i x true)) := by
    induction l with
    | nil => exact .refl _
    | cons i l ih => exact ((seg_new B i).trans ((p.map _).append (p.map _))).append ih
  exact h.trans (redistribute l _ _)

def suffixIdx (k q : Nat) := (List.range k).filter (lateGroup q)
def priorIdx (k q : Nat) := (List.range k).filter (fun i => !lateGroup q i)
theorem partition (k q : Nat) :
    (priorIdx k q ++ suffixIdx k q).Perm (List.range k) :=
  List.perm_append_comm.trans (List.filter_append_perm (lateGroup q) _)

theorem block_both (p : B.Perm A) :
    (blocks (priorIdx k q) false B ++ blocks (suffixIdx k q) true B).Perm (both A k q) := by
  have h := (old_blocks (priorIdx k q) p).append (new_blocks (suffixIdx k q) p)
  rw [←List.append_assoc] at h
  have r := perm_blocks (partition k q) (fun i => A.map (fun x => Mark.mk i x false))
  rw [List.flatMap_append] at r
  exact h.trans (r.append_right _)

theorem prices (m : Metric root X (lifted δ)) (s : l ⊆ X)
    {a : Mark} (ha : a ∈ root::X) :
    walk (code root X (lifted δ) (when t) a) (l.map (code root X (lifted δ) (when t))) =
      travel δ a l := by
  induction l generalizing a with
  | nil =>
    have h := exact_dist (r:=when t) m ha (List.mem_cons_self ..)
    rw [zer] at h;exact h
  | cons j l ih =>
    have ⟨hj,hl⟩ := List.cons_subset.mp s
    rw [List.map_cons,walk,travel,ih hl (.tail _ hj),exact_dist m ha (.tail _ hj)]

theorem priced (m : Metric root X (lifted δ)) (s : l ⊆ X) :
    walk depot (l.map (code root X (lifted δ) (when t))) = travel δ root l := by
  have h := prices (t:=t) m s (List.mem_cons_self ..)
  rwa [zer] at h

theorem radix (a : Mark) : baseDist a root = rad a ∧ baseDist root a = rad a := by
  have e := symm depot a.site
  simp [baseDist,rad,root,self_dist,e,Rat.add_zero,Rat.zero_add]

theorem upperEdge (a b : Mark) (hd : 0 ≤ δ) :
    lifted δ a b ≤ fee δ a + baseDist a b + fee δ b := by
  unfold lifted
  split
  · next e => subst b; simp [baseDist,self_dist];unfold fee;grind
  · exact Rat.le_refl

theorem segment_cost (a : List Job) (b : Bool) (j : Mark)
    (prev : j.group=i ∨ j=root) (hd : 0 ≤ δ) :
    travel δ j (segment i b a) ≤ fee δ j + walk j.site a +
      (a.length:Rat)*(if b then 2*δ else 0) := by
  induction a generalizing j with
  | nil =>
    have u := upperEdge j root hd
    rw [(radix j).1] at u
    change travel δ j [] ≤ _
    rw [travel,walk,List.length_nil]
    have : fee δ root = 0 := rfl
    unfold rad at u;grind
  | cons x a ih =>
    let z := Mark.mk i x false
    let w := Mark.mk i x true
    have e : baseDist j z = dist j.site x := by
      rcases prev with h|h
      · simp [baseDist,z,h]
      · subst j; exact (radix z).2.trans (symm _ _)
    have u := upperEdge j z hd
    have v := upperEdge z w hd
    have jz : fee δ z = 0 := rfl
    have jw : fee δ w = δ := rfl
    have zw : baseDist z w = 0 := by simp [baseDist,z,w,self_dist]
    rw [walk,List.length_cons,Rat.natCast_add]
    cases b with
    | false =>
      change travel δ j (z::segment i false a) ≤ _
      have h := ih z (.inl rfl)
      rw [travel]; change travel δ z _ ≤ _ + walk x a + _ at h
      grind
    | true =>
      change travel δ j (z::w::segment i true a) ≤ _
      have h := ih w (.inl rfl)
      rw [travel,travel]; change travel δ w _ ≤ _ + walk x a + _ at h
      grind
end UnknownLocations.Reverse
