import Offline
namespace UnknownLocations.Observed

/-- Visible consequence of an execution. The reduction only inspects job IDs.
One can forget trajectory details and keep just the first service and the
first-service order. This is a relaxation, not a definition of implementability. -/
structure Log where
  order : List Job
  first : Rat
  finish : Rat

def Feasible (A : List Job) (z : Log) :=
  z.order.Perm A ∧ 0 ≤ z.first ∧
  match z.order with
  | [] => 0 ≤ z.finish
  | x :: l => dist depot x ≤ z.first ∧ x.time ≤ z.first ∧ Timed z.finish x z.first l

def Seen (z : Log) (t : Rat) := z.order ≠ [] ∧ z.first < t
def Before (z : Log) (A B : List Job) :=
  ∃ L R : List Job, L.Perm A ∧ R.Perm B ∧ z.order=L++R

-- A late batch can force the priority test only after actual service away
-- from home. No assumption on the instant when motion first became nonzero.
def Two (a : List Job) := ∃ s t : Rat, ∀ j ∈ a, j.time=s ∨ j.time=t

structure Necessary (Z : List Job → Log) (β : Rat) : Prop where
  feasible : ∀ A, Calendar A → Feasible A (Z A)
  bound : ∀ A, Calendar A → Two A → (Z A).finish ≤ β*OPT A
  first_same : ∀ A B t, Calendar (A++B) → (∀ x ∈ B, t ≤ x.time) →
    Seen (Z A) t → (Z (A++B)).first = (Z A).first
  priority : ∀ A B t, Calendar (A++B) → Simultaneous A → 0 < t →
    (∀ x ∈ A, 0 < dist depot x) → (∀ x ∈ B, x.time = t) →
    Seen (Z (A++B)) t → Before (Z (A++B)) A B

theorem Feasible.pay {z : Log} {A : List Job} {H : Rat} (g : Feasible A z)
    (_pos : 0 ≤ H) (le : ∀ x ∈ A, dist depot x ≤ H) (ne : A ≠ []) :
    z.first + walk depot z.order ≤ z.finish + H := by
  obtain ⟨p,_,h⟩ := g
  cases e : z.order with
  | nil => rw [e] at p; exact False.elim (ne p.symm.eq_nil)
  | cons x l =>
    rw [e] at p h
    have u := le x (p.subset (.head _))
    have b := h.2.2.budget
    rw [walk]; grind

end UnknownLocations.Observed

namespace UnknownLocations.Reverse
open Lift Observed

variable {A B : List Job} {δ H W t β : Rat} {Z : List Job → Log}
    {k q : Nat} {L Y : List Mark}

/-- The radius loss in both branches is at most H, including leaf padding. -/
theorem radii (M : Calendar A) (p : B.Perm A) (eq : walk depot B=H)
    (hd : 0 ≤ δ) (hδ : 2*δ ≤ H) (sub : ∀ x ∈ Y, x.site ∈ A) :
    ∀ x ∈ serial Y δ t, dist depot x ≤ H := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have rad := radius_le M p eq (sub y hy)
  have he := upperEdge root y hd
  have f : fee δ root=0 := rfl
  rw [(radix y).2,f] at he
  have ed := exact_dist (r:=when t) (ground M hd sub) (List.mem_cons_self ..)
    (List.mem_cons.mpr (.inr hy))
  rw [zer] at ed
  rw [ed];unfold fee at he;grind

theorem away (M : Calendar A) (sep : Separated A) (hd : 0 ≤ δ) :
    ∀ j ∈ first A k δ, 0 < dist depot j := by
  intro j hj
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  have met : Metric root (labels A k) (lifted δ) :=
    ground M hd (fun _ h => (tag h).1)
  have ed := exact_dist (r:=when 0) met (List.mem_cons_self ..) (.tail _ hy)
  rw [zer] at ed
  have h := (tag hy).1
  have ne : root ≠ y := fun e => base_ne M (by rw [← e] at h; exact h)
  have nz := (List.pairwise_cons.mp sep).1 y.site h
  have g := M.valid depot (.head _) y.site (.tail _ h)
  rw [ed,lifted,ite_eq_right ne,(radix y).2]
  have e : fee δ root=0 := rfl
  have e' : fee δ y=0 := by simp [fee,(tag hy).2.1]
  rw [e,e',rad,symm]; grind

def markOrder (Y : List Mark) (l : List Job) := l.map (back root Y)
def keepOld (Y : List Mark) (l : List Job) :=
  (markOrder Y l).filter (fun m => !m.leaf)

theorem restored (M : Calendar A) (hd : 0 ≤ δ) (_cleanY : (root::Y).Nodup)
    (sub : ∀ x ∈ Y, x.site ∈ A) (pm : B.Perm (serial Y δ t)) :
    (markOrder Y B).Perm Y ∧
      travel δ root (markOrder Y B) = walk depot B := by
  obtain ⟨l,u,e⟩ := Static.pull (code root Y (lifted δ) (when t)) pm
  have eq : markOrder Y B = l := by
    rw [←e,markOrder,List.map_map]
    exact (List.map_congr_left (g:=id) (fun x h => retrieve (.tail _ (u.subset h)))).trans (List.map_id _)
  rw [eq]
  exact ⟨u,by rw [←e,priced (ground M hd sub) u.subset]⟩

theorem filter_old (p : L.Perm (both A k q)) :
    (L.filter (fun m => !m.leaf)).Perm (labels A k) := by
  have a : (labels A k).filter (fun m => !m.leaf) = labels A k :=
    List.filter_eq_self.mpr (fun _ h => by simp [(tag h).2.1])
  have b : (more A k q).filter (fun m => !m.leaf) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ h => by simp [(tag h).2.1])
  have f := p.filter (fun m => !m.leaf)
  rwa [both,List.filter_append,a,b,List.append_nil] at f

theorem both_order (_M : Calendar A) (h : Before (Z (second A k q δ t))
    (first A k δ) (news A k q δ t)) :
    ∃ R : List Mark, R.Perm (more A k q) ∧
      markOrder (both A k q) (Z (second A k q δ t)).order =
        keepOld (both A k q) (Z (second A k q δ t)).order ++ R := by
  let o := code root (both A k q) (lifted δ) (when t)
  have oldEq : first A k δ = (labels A k).map o := by
    have eq := unchanged (A:=A) (k:=k) (δ:=δ) (t:=t) (q:=q)
    change ((labels A k ++ more A k q).map o) = first A k δ ++ (more A k q).map o at eq
    rw [List.map_append] at eq
    exact (List.append_cancel_right eq).symm
  obtain ⟨l,r,lp,rp,cat⟩ := h
  rw [oldEq] at lp
  obtain ⟨u,pu,eu⟩ := Static.pull o lp
  obtain ⟨v,pv,ev⟩ := Static.pull o rp
  have a : markOrder (both A k q) (Z (second A k q δ t)).order = u++v := by
    rw [cat,←eu,←ev,←List.map_append,markOrder,List.map_map]
    have inc : u++v ⊆ both A k q := (pu.append pv).subset
    exact (List.map_congr_left (g:=id) (fun _ h => retrieve (.tail _ (inc h)))).trans (List.map_id _)
  refine ⟨v,pv,?_⟩
  have b : u.filter (fun m => !m.leaf) = u :=
    List.filter_eq_self.mpr (fun _ h => by simp [(tag (pu.subset h)).2.1])
  have c : v.filter (fun m => !m.leaf) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ h => by simp [(tag (pv.subset h)).2.1])
  rw [keepOld,a,List.filter_append,b,c,List.append_nil]

end UnknownLocations.Reverse
