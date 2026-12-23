import StaticCore.ForestRun
namespace OnlineRTSP.Bit
open Stack Network
variable {U : Type} [DecidableEq U]

def touches (x : U) (e : Edge U) := decide (e.1=x) || decide (e.2=x)
def farSide (x : U) (e : Edge U) := if e.1=x then e.2 else e.1

theorem findEdge (x : U) (g : Graph U) :
    (g.find? (touches x)).map (fun e => (farSide x e,g.erase e)) = select x g := by
  induction g with
  | nil => rfl
  | cons e l ih =>
    rw [List.find?,select]
    by_cases a : e.1=x
    · simp [touches,a,farSide]
    by_cases b : e.2=x
    · simp [touches,a,b,farSide]
    have m : touches x e=false := by simp [touches,a,b]
    rw [m,ite_eq_right a,ite_eq_right b,←ih]
    dsimp only
    cases q : l.find? (touches x) with
    | none => rfl
    | some u =>
      have k := List.find?_some q
      have n : e≠u := by intro h;rw [h] at m;grind
      simp only [Option.map_some]
      rw [List.erase_cons_tail (by simpa using n)]

theorem select_small {x y : U} {g l : Graph U} (h : select x g=some (y,l)) :
    l.Sublist g ∧ l.length+1=g.length := by
  rw [←findEdge] at h
  obtain ⟨a,t,e⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨List.erase_sublist,(List.perm_cons_erase (List.mem_of_find?_eq_some t)).length_eq.symm⟩

def along (q : U × Graph U) := (select q.1 q.2).getD q

theorem along_chain (x : U) (g : Graph U) (k : Nat) :
    repeatN along (x,g) k=Network.chain k x g := by
  induction k generalizing x g with
  | zero => rfl
  | succ k ih =>
    rw [repeat_succ,along,Network.chain]
    cases e : select x g with
    | none =>
      rw [Option.getD_none,ih]
      cases k <;> simp [Network.chain,e]
    | some v => exact ih v.1 v.2

theorem along_shrinks (x : U) (g : Graph U) (k : Nat) :
    (Network.chain k x g).2.Sublist g := by
  induction k generalizing x g with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    rw [Network.chain]
    cases e : select x g with
    | none => exact List.Sublist.refl _
    | some v => exact (ih v.1 v.2).trans (select_small e).1

variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs l roots : ∀ i, List (V i)}
    {a b : ∀ i, V i} {e : ∀ i, Edge (V i)}
    {d : ∀ i, Space (V i)} {w : ∀ i, Edge (V i) → Rat} {g : ∀ i, Graph (V i)}

theorem Calc.select (h : Calc n s g) (x : Calc n s a) :
    Calc n s (fun i => Network.select (a i) (g i)) := by
  have sel := h.find (fun i => touches (a i)) (fun v ctx =>
    (v.fst.eq (x.pull Visit.i ctx)).or (v.snd.eq (x.pull Visit.i ctx)))
  have z := sel.option (fun i t => t.map (fun e => (farSide (a i) e,(g i).erase e)))
    (PT.const h.input .tip) (by
      intro J v p u _ ctx edge
      have z := Calc.ifThen (edge.fst.eq (x.pull p ctx)) edge.snd edge.fst
      exact (z.pair ((h.pull p ctx).erase edge)).some.same (fun j => by simp [farSide]))
  exact z.same (fun _ => findEdge ..)

theorem Pool.chain (pool : Pool n s vs) (h : Calc n s g) (x : Calc n s a) :
    Calc n s (fun i => Network.chain (g i).length (a i) (g i)) := by
  have cost := (pool.bound.plus h.bound).plus (Bounded.const n 1)
  have out : Calc n s (fun i => repeatN along (a i,g i) (g i).length) := by
    apply h.asDisplay.num.loop (x.pair h) cost
    · intro i k _
      rw [along_chain]
      let v := Network.chain k (a i) (g i)
      change width (v.1,v.2) ≤ _
      rw [width_pair]
      exact Nat.add_le_add (Nat.add_le_add (width_mem (pool.full i _))
        (sub_width (along_shrinks ..))) (Nat.le_refl _)
    · intro J z p k _ _ old
      exact (old.snd.select old.fst).getD old
  exact out.same (fun _ => along_chain ..)

end OnlineRTSP.Bit
