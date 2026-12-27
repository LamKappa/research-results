import Candidate.Offline2087.Dormant

/-! Deterministic pruning. A step may touch a previously pruned block.
Its precise effect on the missing vertices is a set union, a fact used
to transport saturation through *all* steps. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment
open OnlineRTSP.Bit (repeatN)
variable {V : Type}

def trim (C : Side V) (g : Graph V) :=
  g.filter (fun e => !(C e.1 || C e.2))
def leaf (g : Graph V) (C : Side V) := decide (degree g C=1)
def stopAt (L : List (Side V)) (g : Graph V) := L.find? (leaf g)
def dropLeaf (L : List (Side V)) (g : Graph V) :=
  match stopAt L g with
  | none => g
  | some C => trim C g

def prune (L : List (Side V)) (g : Graph V) :=
  repeatN (dropLeaf L) g g.length

variable {o : V} {g : Graph V} {C : Side V}

theorem unique_cross (h : degree g C=1) :
    ∃ e ∈ g, crosses C e=true ∧ ∀ a ∈ g, crosses C a=true → a=e := by
  rw [degree_integral] at h
  have e : (g.filter (crosses C)).length=1 :=
    Rat.natCast_inj.mp (by rw [Rat.natCast_ofNat];exact h)
  obtain ⟨v,eq⟩ := List.length_eq_one_iff.mp e
  have m := List.mem_filter.mp (show v ∈ g.filter (crosses C) by rw [eq];exact .head _)
  refine ⟨v,m.1,m.2,fun a k q => ?_⟩
  have h₁ := List.mem_filter.mpr ⟨k,q⟩
  rw [eq] at h₁;exact List.mem_singleton.mp h₁

theorem step_smaller (h : degree g C=1) : (trim C g).length < g.length := by
  obtain ⟨e,m,q,_⟩ := unique_cross h
  apply Nat.lt_of_not_ge;intro k
  have t := List.length_filter_eq_length_iff.mp
    (show (trim C g).length=g.length from Nat.le_antisymm (List.length_filter_le ..) k) e m
  unfold crosses at q;grind

theorem trim_covers (ok : attached [o] g) (away : C o=false) (h : degree g C=1)
    (S : Side V) (root : S o=true) (const : ConstantOn S (trim C g))
    {v : V} (m : v ∈ vertices g) (out : C v=false) : S v=true := by
  obtain ⟨e,_,t,only⟩ := unique_cross h
  let Z := if C e.1 then S e.2 else S e.1
  let T : Side V := fun x => if C x then Z else S x
  have t₀ : T o=true := by simp [T,away,root]
  have i : ConstantOn T g := by
    intro a p
    by_cases b : C a.1 = C a.2
    · by_cases c : C a.1=true
      · have c' : C a.2=true := b.symm.trans c
        simp [T,c,c']
      · have c₁ : C a.1=false := by grind
        have c₂ := b.symm.trans c₁
        have w := const a (List.mem_filter.mpr ⟨p,by simp [c₁,c₂]⟩)
        simpa only [T,c₁,c₂,Bool.false_eq_true,ite_false] using w
    · have u := only a p (by unfold crosses;grind)
      subst a;unfold T Z;unfold crosses at t;grind
  have s := constant_of_attached ok (fun _ j => by
    obtain rfl := List.mem_singleton.mp j;exact t₀) i _ m
  simpa [T,out] using s

theorem trim_attached (ok : attached [o] g) (away : C o=false) (h : degree g C=1) :
    attached [o] (trim C g) := by
  intro S r t e m
  obtain ⟨p,v⟩ := List.mem_filter.mp m
  obtain ⟨a,b⟩ := endpoints _ _ p
  exact ⟨trim_covers ok away h S (r _ (.head _)) t a (by grind),
    trim_covers ok away h S (r _ (.head _)) t b (by grind)⟩

theorem prune_sub (L : List (Side V)) (g : Graph V) (k : Nat) :
    (repeatN (dropLeaf L) g k).Sublist g := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    rw [repeatN,dropLeaf]
    split
    · exact ih
    · exact List.filter_sublist.trans ih

variable [DecidableEq V] {vs : List V} {p : V → Rat} {z : List (Lot V)} {lam : Rat}

theorem trim_absent (ok : attached [o] g) (away : C o=false) (h : degree g C=1) :
    absent o (trim C g)=join (absent o g) C := by
  have eq (v : V) : v ∈ o::vertices (trim C g) ↔ (v ∈ o::vertices g ∧ C v=false) := by
    constructor
    · intro k
      rcases List.mem_cons.mp k with rfl|m
      · exact ⟨.head _,away⟩
      obtain ⟨e,t,w⟩ := (vertex_iff ..).mp m
      obtain ⟨u,n⟩ := List.mem_filter.mp t
      exact ⟨.tail _ ((vertex_iff ..).mpr ⟨_,u,w⟩),by grind⟩
    · rintro ⟨m,c⟩
      rcases List.mem_cons.mp m with rfl|w
      · exact .head _
      let S : Side V := fun v => decide (v ∈ o::vertices (trim C g))
      have constant : ConstantOn S (trim C g) := by
        intro e t
        have f := endpoints _ _ t
        have a : S e.1=true := decide_eq_true (.tail _ f.1)
        have b : S e.2=true := decide_eq_true (.tail _ f.2)
        exact a.trans b.symm
      exact of_decide_eq_true (trim_covers ok away h S (decide_eq_true (.head _)) constant w c)
  funext v
  have := eq v;unfold absent join;grind

structure Pruned (vs : List V) (o : V) (p : V → Rat) (z : List (Lot V)) (lam : Rat)
    (L : List (Side V)) (g : Graph V) : Prop where
  rooted : attached [o] g
  unused : Saturated vs o p z lam (absent o g)
  stable : ∀ S ∈ L, degree g S ≠ 1

theorem prune_steps (L : List (Side V)) (a : Budget vs o z p lam)
    (dead : ∀ C ∈ L, Saturated vs o p z lam C) (ok : attached [o] g)
    (missing : Saturated vs o p z lam (absent o g)) {k : Nat} (r : g.length ≤ k) :
    Pruned vs o p z lam L (repeatN (dropLeaf L) g k) := by
  induction k generalizing g with
  | zero =>
    refine ⟨ok,missing,fun C _ q => ?_⟩
    change degree g C=1 at q
    have := step_smaller q;omega
  | succ k ih =>
    rw [Bit.repeat_succ]
    cases t : stopAt L g with
    | none =>
      have e : dropLeaf L g=g := by rw [dropLeaf,t]
      have same (n) : repeatN (dropLeaf L) g n=g := by
        induction n with
        | zero => rfl
        | succ n l => rw [repeatN,l,e]
      rw [e,same]
      refine ⟨ok,missing,fun C m q => ?_⟩
      exact List.find?_eq_none.mp t _ m (decide_eq_true q)
    | some C =>
      have e := dead C (List.mem_of_find?_eq_some t)
      have found : leaf g C=true := List.find?_some t
      have fix : degree g C=1 := of_decide_eq_true found
      have next := (closure a missing e).2
      rw [←trim_absent ok e.1 fix] at next
      rw [dropLeaf,t]
      exact ih (g:=trim C g) (trim_attached ok e.1 fix) next (by have := step_smaller fix;omega)

end Offline2087.Quota
