import JobTime
namespace UnknownLocations.Cost
open OnlineRTSP.Stack OnlineRTSP.Bit

variable {I : Type} {n : I → Nat} {s : I → Expr}
    {v l : I → List Job} {e : I → List Edge}

theorem choose_time (h : Ready n s v) (g : Ready n s l) :
    Ready n s (fun i => choices (v i) (l i)) := by
  unfold choices
  apply g.flatMap
  intro z a ctx
  have data := ((g.const depot).cons h).inMap ctx
  apply data.mapWith
  exact fun b ctx' => (a.inMap ctx').pair b

theorem best_size (l : List Edge) : width (best l) ≤ width l+2 := by
  cases e : best l with
  | none => change 1 ≤ _; omega
  | some a =>
    have ne : l ≠ [] := by intro q; simp [q,best] at e
    obtain ⟨b,h,u,_⟩ := best_ok l ne
    rw [h] at e
    cases e
    change width (a,()) ≤ _
    rw [width_pair]
    have hw : width ()=1 := rfl
    have := width_mem u
    omega

theorem best_time (h : Ready n s e) : Ready n s (fun i => best (e i)) := by
  apply rightScan h (fun _ => best) (h.const none)
  · apply ((h.bound.plus (Bounded.const _ 2)).reindex OnlineRTSP.Bit.Visit.i).le
    intro j
    exact Nat.le_trans (best_size _) (Nat.add_le_add_right (prior_bound j) _)
  · intro z a p _
    have q := p.fromOpt a
    have test := (distance a.fst a.snd).ratLe (distance q.fst q.snd)
    apply (test.ite a q).some.same
    intro j
    rw [best]
    cases best j.prev.reverse <;> simp [UnknownLocations.weight] <;> grind

def advance (v : List Job × List Job) :=
  match best (choices v.1 v.2) with
  | none => v
  | some (x,b) => (insertAt b x v.1,v.2.erase x)

theorem advance_time {t : I → List Job × List Job} (h : Ready n s t) :
    Ready n s (fun i => advance (t i)) := by
  have b := best_time (choose_time h.fst h.snd)
  have e := b.fromOpt (h.const (depot,depot))
  have a := (insert e.snd e.fst h.fst).pair (h.snd.calc.erase e.fst.calc).use
  apply (b.present.ite a h).same
  intro i; unfold advance; cases best (choices (t i).1 (t i).2) <;> rfl

theorem advance_size (v : List Job × List Job) : width (advance v) = width v := by
  rcases v with ⟨a,b⟩
  unfold advance
  cases eq : best (choices a b) with
  | none => rfl
  | some j =>
    have ne : choices a b ≠ [] := by intro e; simp [e,best] at eq
    obtain ⟨⟨x,y⟩,h,u,_⟩ := best_ok _ ne
    rw [h] at eq
    cases eq
    have p := perm_size (List.perm_cons_erase (choices_mem.mp u).1)
    have q := perm_size (insert_perm y x a)
    rw [width_cons] at p q
    change width (insertAt y x a,b.erase x) = width (a,b)
    rw [width_pair,width_pair];omega

theorem iterate_size (k : Nat) (v : List Job × List Job) :
    width (repeatN advance v k) = width v := by
  induction k with
  | zero => rfl
  | succ n ih => rw [repeatN,advance_size,ih]

theorem iterates (k : Nat) (a b : List Job) :
    (repeatN advance (a,b) k).1 = grow k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [repeat_succ,advance,grow]
    cases e : best (choices a b) with
    | none =>
      have same (m : Nat) : repeatN advance (a,b) m=(a,b) := by
        induction m with
        | zero => rfl
        | succ j r => rw [repeatN,r];simp [advance,e]
      exact congrArg Prod.fst (same k)
    | some j => exact ih _ _

theorem prim_time (h : Ready n s l) : Ready n s (fun i => fallback (l i)) := by
  have a := (h.nil Job).pair h
  have b := h.unary.loop (f:=fun _ => advance) a.calc a.bound
    (fun i k _ => Nat.le_of_eq (iterate_size k _))
    (fun _ _ _ _ g => (advance_time g.use).calc)
  exact b.fst.use.same (fun _ => iterates ..)
#print axioms prim_time
end UnknownLocations.Cost
