import Candidate.BitAccess
namespace OnlineRTSP.Bit
open Stack
variable {I : Type} {n m : I → Nat} {s : I → Expr} {d : ∀ i, Data (m i)}
    {r : ∀ i, Calendar (m i)}

theorem tag_eq {k : Nat} (x y : Site k) : (tagSite x=tagSite y) ↔ x=y :=
  ⟨site_tag_inj x y,congrArg tagSite⟩

theorem Ready.toSite {x : ∀ i, Fin (m i)} (h : Ready n s (fun i => (x i).val)) :
    Ready n s (fun i => tagSite (Option.some (x i))) := h.add (h.const 1)

theorem Ready.siteEq {x y : ∀ i, Site (m i)} (h : Ready n s (fun i => tagSite (x i)))
    (g : Ready n s (fun i => tagSite (y i))) :
    Ready n s (fun i => decide (x i=y i)) :=
  (h.eq g).same (fun i => by apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq,tag_eq])

theorem Access.shadow (h : Access n s m d r) :
    Access n s m (fun i => OnlineRTSP.shadow (d i)) (fun i => shifted (d i) (r i)) := by
  refine ⟨h.dim,?_,?_,?_⟩
  · apply h.dim.matrix
    intro J z p x y ctx a b
    have e := h.pull p ctx
    have len := ((e.halfAt a).ratAdd (e.price a b)).ratAdd (e.halfAt b)
    exact ((a.siteEq b).ite (a.const 0) len).same (fun i => by simp [OnlineRTSP.shadow,edge])
  · exact (h.dim.indices.transform (fun _ _ => (0:Rat)) (fun x _ => x.const 0)).values
  · refine (h.dim.indices.transform (fun i => shifted (d i) (r i)) ?_).values
    intro z x ctx
    have e := h.pull Visit.i ctx
    exact (e.date x).ratAdd (e.halfAt x.toSite)

theorem sub_width {A : Type} [Codec A] {l v : List A} (e : l.Sublist v) : width l ≤ width v := by
  induction e with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [width_cons];omega
  | cons_cons _ _ ih => rw [width_cons,width_cons];omega

theorem reps_sub {u : Nat} (d : Data u) (l : List (Fin u)) :
    (representatives d l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons a l ih =>
    rw [representatives]
    split
    · exact .cons _ ih
    · exact .cons_cons _ ih

theorem any_test {A X : Type} (p : A → Bool) (f : A → X) (l : List A) :
    (!((l.filter p).map f).isEmpty) = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [List.any_cons,e] at ih ⊢ <;> exact ih

theorem Display.any {A : I → Type} {l : ∀ i, List (A i)} {X : Type} [Codec X] {f : ∀ i, A i → X}
    (h : Display n s l f) (p : ∀ i, A i → Bool)
    (go : ∀ {z : Visit l → Expr},
      Ready (fun j => n j.i) z (fun j => f j.i j.a) →
      Ready (fun j => n j.i) z (fun j => s j.i) →
      Ready (fun j => n j.i) z (fun j => p j.i j.a)) :
    Ready n s (fun i => (l i).any (p i)) :=
  (h.select p go).values.isEmpty.not.same (fun _ => any_test ..)

theorem Access.reps (h : Access n s m d r) :
    Display n s (fun i => centres (d i)) (fun _ => Fin.val) := by
  let F := fun i (l : List (Fin (m i))) => (representatives (d i) l.reverse).map Fin.val
  let v := fun i => (List.finRange (m i)).reverse
  have data := h.dim.indices.rev
  have size : Bounded (fun j : Visit v => n j.i) (fun j => width (j.prefixValue F)) := by
    apply (data.values.bound.reindex Visit.i).le
    intro j
    apply Nat.le_trans (sub_width ((reps_sub (d j.i) j.prev.reverse).map Fin.val))
    rw [List.map_reverse,width_reverse]
    exact j.widthPrev (fun _ => Fin.val)
  have run : Ready n s (fun i => F i (v i)) := by
    apply data.scan F (h.jobs.nil Nat) size
    intro z x previous ctx
    have e := h.pull Visit.i ctx
    have a : Ready _ z (fun j => j.a.val) := x
    have o : Ready (fun j => n j.i) z (fun j => tagSite (none : Site (m j.i))) := x.const 0
    have depot := (e.price a.toSite o).ratEq (a.const 0)
    have prev : Display (fun j => n j.i) z
        (fun j => representatives (d j.i) j.prev.reverse) (fun _ => Fin.val) := previous
    have used : Ready (fun j => n j.i) z (fun j =>
        (representatives (d j.i) j.prev.reverse).any
        (fun b => decide ((d j.i).dist (some j.a) (some b) = 0))) := by
      apply prev.any
      intro z' b q
      exact ((e.pull Visit.i q).price (a.toSite.pull Visit.i q) b.toSite).ratEq (q.const 0)
    apply ((depot.or used).ite previous (a.cons previous)).same
    intro j
    simp only [Visit.extension,Visit.prefixValue,F,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,representatives, Bool.or_eq_true,decide_eq_true_eq]
    split <;> rfl
  apply run.same
  intro i
  simp [F,v,centres]

end OnlineRTSP.Bit
