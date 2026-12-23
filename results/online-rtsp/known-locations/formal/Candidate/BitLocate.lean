import Candidate.BitShadow
namespace OnlineRTSP.Bit
open Stack
variable {I : Type} {n m : I → Nat} {s : I → Expr} {d : ∀ i, Data (m i)}
    {r : ∀ i, Calendar (m i)}

theorem get_centre {k : Nat} (d : Data k) (x : Fin (size d)) :
    (centres d)[x.val]?=some (centre d x) := by
  rw [List.getElem?_eq_getElem x.isLt];rfl

theorem find_tag {k : Nat} (l : List (Fin k)) (p : Fin k → Bool) :
    ((l.filter p).map (fun a => a.val+1)).headD 0=tagSite (l.find? p) := by
  induction l with
  | nil => rfl
  | cons a l _ =>
    cases e : p a <;> simp [List.find?,e,tagSite]
    cases l.find? p <;> rfl

theorem Access.represent (h : Access n s m d r) {x : ∀ i, Fin (size (d i))}
    (a : Ready n s (fun i => (x i).val)) : Ready n s (fun i => (centre (d i) (x i)).val) :=
  h.reps.values.indexOf a (a.const 0) (fun i => by rw [List.getElem?_map,get_centre];rfl)

theorem Access.expand (h : Access n s m d r) {x : ∀ i, Site (size (d i))}
    (a : Ready n s (fun i => tagSite (x i))) :
    Ready n s (fun i => tagSite (expandSite (d i) (x i))) := by
  have t := h.reps.transform (fun _ v => v.val+1) (fun v _ => v.add (v.const 1))
  apply ((a.const 0).cons t.values).indexOf a (a.const 0)
  intro i
  cases x i with
  | none => rfl
  | some j =>
    rw [tagSite,List.getElem?_cons_succ,List.getElem?_map,get_centre];rfl

theorem Access.locate (h : Access n s m d r) {x : ∀ i, Fin (m i)}
    (a : Ready n s (fun i => (x i).val)) :
    Ready n s (fun i => tagSite (OnlineRTSP.locate (d i) (x i))) := by
  have u : Unary n s (fun i => size (d i)) := h.reps.num
  let check := fun i (j : Fin (size (d i))) =>
    decide ((d i).dist (some (x i)) (some (centre (d i) j)) = 0)
  have cand : Display n s (fun i => (List.finRange (size (d i))).filter (check i))
      (fun _ => Fin.val) := by
    apply u.indices.select
    intro z v ctx
    have e := h.pull Visit.i ctx
    have t := e.represent v
    exact (e.price (a.toSite.pull Visit.i ctx) t.toSite).ratEq (ctx.const 0)
  have t := cand.transform (fun _ j => j.val+1) (fun v _ => v.add (v.const 1))
  exact (t.values.headD (a.const 0)).same (fun i => find_tag _ (check i))

theorem Access.cluster (h : Access n s m d r) {x : ∀ i, Site (size (d i))}
    (a : Ready n s (fun i => tagSite (x i))) :
    Display n s (fun i => OnlineRTSP.cluster (d i) (x i)) (fun _ => Fin.val) := by
  unfold OnlineRTSP.cluster
  apply h.dim.indices.select
  intro z v ctx
  exact ((h.pull Visit.i ctx).locate v).siteEq (a.pull Visit.i ctx)

theorem latest_eq {k : Nat} (r : Calendar k) (l : List (Fin k)) :
    (l.map r).reverse.foldl (fun v t => max t v) 0 = latest r l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,latest]

theorem peak_width (l : List Rat) (v : Rat) :
    width (l.foldl (fun x t => max t x) v) ≤ width l + width v := by
  induction l generalizing v with
  | nil => rw [List.foldl_nil];omega
  | cons a l ih =>
    rw [List.foldl_cons,width_cons]
    have p := ih (max a v)
    rw [Rat.max_def] at p ⊢;split at p <;> grind

theorem Ready.peak {l : I → List Rat} (h : Ready n s l) :
    Ready n s (fun i => (l i).reverse.foldl (fun v t => max t v) 0) := by
  have short : SmallSteps n (fun i => (l i).reverse) (fun _ => (0:Rat))
      (fun _ v t => max t v) := by
    apply ((h.rev.reindex AtStep.i).bound.plus (Bounded.const _ (width (0:Rat)))).le
    intro j
    exact Nat.le_trans (peak_width j.prev 0) (Nat.add_le_add j.prev_le (Nat.le_refl _))
  exact h.rev.foldWith (h.const 0) short (fun t v _ => t.ratMax v)

theorem Access.latest (h : Access n s m d r) {x : ∀ i, Site (size (d i))}
    (a : Ready n s (fun i => tagSite (x i))) :
    Ready n s (fun i => OnlineRTSP.latest (r i) (OnlineRTSP.cluster (d i) (x i))) := by
  have u := (h.cluster a).transform r (fun v ctx => (h.pull Visit.i ctx).date v)
  exact u.values.peak.same (fun _ => latest_eq ..)

theorem latest_group {k : Nat} (d : Data k) (r : Calendar k) (v : Valid r) (x : Fin (size d)) :
    latest r (cluster d (some x))=grouped d r x := by
  have l := latest_ge r ((mem_cluster ..).mpr (winner_in d r x))
  have u := (latest_le r (cluster d (some x)) (grouped d r x)).mpr
    ⟨grouped_nonnegative d v x,fun _ z => winner_ge d r ((mem_cluster ..).mp z)⟩
  exact Rat.le_antisymm u l

theorem Access.reduce (h : Access n s m d r) (valid : ∀ i, Valid (r i)) :
    Access n s (fun i => size (d i)) (fun i => reduced (d i)) (fun i => grouped (d i) (r i)) := by
  have u : Unary n s (fun i => size (d i)) := h.reps.num
  refine ⟨u,?_,?_,?_⟩
  · apply u.matrix
    intro J z p x y ctx a b
    have e := h.pull p ctx
    exact e.price (e.expand a) (e.expand b)
  · exact (u.indices.transform (fun _ _ => (0:Rat)) (fun v _ => v.const 0)).values
  · refine (u.indices.transform (fun i => grouped (d i) (r i)) ?_).values
    intro z a ctx
    exact ((h.pull Visit.i ctx).latest a.toSite).same
      (fun j => latest_group _ _ (valid j.i) j.a)

end OnlineRTSP.Bit
