import Candidate.BitIndex
namespace OnlineRTSP.Bit
open Stack
variable {I : Type} {n m : I → Nat} {s : I → Expr} {d : ∀ i, Data (m i)}
    {r : ∀ i, Calendar (m i)}

structure Access (n : I → Nat) (s : I → Expr) (m : I → Nat)
    (d : ∀ i, Data (m i)) (r : ∀ i, Calendar (m i)) : Prop where
  dim : Unary n s m
  dist : Ready n s (fun i => distances (d i))
  jobs : Ready n s (fun i => (List.finRange (m i)).map (d i).work)
  dates : Ready n s (fun i => (List.finRange (m i)).map (r i))

theorem Access.pull (h : Access n s m d r) {J : Type} (p : J → I) {z : J → Expr}
    (q : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Access (fun j => n (p j)) z (fun j => m (p j)) (fun j => d (p j)) (fun j => r (p j)) :=
  ⟨(h.dim.reindex p).after q,h.dist.pull p q,h.jobs.pull p q,h.dates.pull p q⟩

theorem Access.reindex (h : Access n s m d r) {J : Type} (p : J → I) :
    Access (fun j => n (p j)) (fun j => s (p j)) (fun j => m (p j)) (fun j => d (p j))
      (fun j => r (p j)) := h.pull p (PT.id (h.dist.input.reindex p))

theorem Access.price (h : Access n s m d r) {x y : ∀ i, Site (m i)}
    (a : Ready n s (fun i => tagSite (x i))) (b : Ready n s (fun i => tagSite (y i))) :
    Ready n s (fun i => (d i).dist (x i) (y i)) :=
  h.dist.indexOf ((a.mul (h.dim.value.add (a.const 1))).add b) (a.const 0)
    (fun i => flat_loc (d i) (x i) (y i))

theorem Access.service (h : Access n s m d r) {x : ∀ i, Fin (m i)}
    (a : Ready n s (fun i => (x i).val)) : Ready n s (fun i => (d i).work (x i)) :=
  h.jobs.indexOf a (a.const 0) (fun i => by rw [List.getElem?_map,fin_loc];rfl)

theorem Access.date (h : Access n s m d r) {x : ∀ i, Fin (m i)}
    (a : Ready n s (fun i => (x i).val)) : Ready n s (fun i => r i (x i)) :=
  h.dates.indexOf a (a.const 0) (fun i => by rw [List.getElem?_map,fin_loc];rfl)

theorem Access.workAt (h : Access n s m d r) {x : ∀ i, Site (m i)}
    (a : Ready n s (fun i => tagSite (x i))) :
    Ready n s (fun i => match x i with | none => (0:Rat) | some y => (d i).work y) := by
  have l := (a.const (0:Rat)).cons h.jobs
  apply l.indexOf a (a.const 0)
  intro i
  cases x i with
  | none => rfl
  | some y => rw [tagSite,List.getElem?_cons_succ,List.getElem?_map,fin_loc];rfl

theorem Access.halfAt (h : Access n s m d r) {x : ∀ i, Site (m i)}
    (a : Ready n s (fun i => tagSite (x i))) :
    Ready n s (fun i => half (d i) (x i)) := by
  apply ((h.workAt a).ratDiv (a.const 2)).same
  intro i
  cases x i <;> simp [half] <;> decide +kernel

theorem Access.initial (k : Nat) :
    Access (ask (k:=k)) entry Query.n Query.data calendar := by
  have h := Ready.fst (initialFields k)
  have m := (count k).value.add (h.const 1)
  have c := m.mul m
  refine ⟨count k,?_,?_,calculate k⟩
  · exact (h.take c).same (fun i => by
      rw [←distances_length i.data,knownFields,List.take_left])
  · exact (h.drop c).same (fun i => by
      rw [←distances_length i.data,knownFields,List.drop_left])

theorem Unary.matrix (t : Unary n s m) (d : ∀ i, Data (m i))
    (step : ∀ {J : Type} {z : J → Expr} (p : J → I) (x y : ∀ j, Site (m (p j))),
       Ready (fun j => n (p j)) z (fun j => s (p j)) →
       Ready (fun j => n (p j)) z (fun j => tagSite (x j)) →
       Ready (fun j => n (p j)) z (fun j => tagSite (y j)) →
       Ready (fun j => n (p j)) z (fun j => (d (p j)).dist (x j) (y j))) :
    Ready n s (fun i => distances (d i)) := by
  have rows : Display n s (fun i => OnlineRTSP.sites (m i))
      (fun i x => (OnlineRTSP.sites (m i)).map ((d i).dist x)) := by
    apply t.sites.transform
    intro z a ctx
    have col := t.sites.pull Visit.i ctx
    refine (col.transform (fun j y => (d j.i).dist j.a y) ?_).values
    intro z' b ctx'
    exact step (z:=z') (fun v => v.i.i) (fun v => v.i.a) (fun v => v.a)
      (ctx.pull Visit.i ctx') (a.pull Visit.i ctx') b
  exact rows.values.flatten.same (fun _ => List.flatMap_def.symm)

end OnlineRTSP.Bit
