import StaticCore.BitFamily
namespace OnlineRTSP.Bit
open Stack

variable {I : Type} {A : I → Type} {X Y : Type} {l : ∀ i, List (A i)}
    {f : ∀ i, A i → X} {n : I → Nat} {s : I → Expr}

theorem visit_exists {i : I} {x : A i} (m : x ∈ l i) :
    ∃ (u v : List (A i)), l i=u++x::v := List.mem_iff_append.mp m

variable [Codec X] [Codec Y]

theorem Display.rev (h : Display n s l f) :
    Display n s (fun i => (l i).reverse) f :=
  h.values.rev.same (a':=fun i => (l i).reverse.map (f i)) (fun i => by simp)

theorem Display.num (h : Display n s l f) : Unary n s (fun i => (l i).length) := by
  have t := h.values.unary
  simp only [List.length_map] at t
  exact t

theorem Display.transform (h : Display n s l f) (g : ∀ i, A i → Y)
    (go : ∀ {z : Visit l → Expr},
      Ready (fun j => n j.i) z (fun j => f j.i j.a) →
      Ready (fun j => n j.i) z (fun j => s j.i) →
      Ready (fun j => n j.i) z (fun j => g j.i j.a)) :
    Display n s l g := by
  have arg : Bounded (fun j : Visit l => n j.i) (fun j => width (f j.i j.a,s j.i)) := by
    apply (((h.values.bound.reindex Visit.i).plus (h.values.input.reindex Visit.i)).plus
      (Bounded.const _ 1)).le
    intro j;rw [width_pair]
    exact Nat.add_le_add (Nat.add_le_add (j.short f) (Nat.le_refl _)) (Nat.le_refl _)
  have start := Ready.id (a:=fun j : Visit l => (f j.i j.a,s j.i)) arg
  obtain ⟨p,m⟩ := (go start.fst start.snd).bound
  obtain ⟨q,qb⟩ := h.num.bound
  let F := fun i (u : List (A i)) => u.map (g i)
  have size : Bounded (fun j : Visit l => n j.i) (fun j => width (j.prefixValue F)) := by
    refine ⟨(p+1)*q+1,fun j => ?_⟩
    change width (j.prev.map (g j.i)) ≤ (p.atN (n j.i)+1)*q.atN (n j.i)+1
    have lim : ∀ y ∈ j.prev.map (g j.i), width y ≤ p.atN (n j.i) := by
      intro y hy
      obtain ⟨a,e,rfl⟩ := List.mem_map.mp hy
      obtain ⟨u,v,r⟩ := visit_exists (l:=l) (i:=j.i) (x:=a) (by rw [j.eq];simp [e])
      exact m ⟨_,u,a,v,r⟩
    apply Nat.le_trans (width_list lim)
    rw [List.length_map]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans j.steps (qb j.i))) (Nat.le_refl _)
  apply h.scan F (h.values.nil _) size
  intro z a v ctx
  have u := go a ctx
  exact (v.append (u.cons (u.nil _))).same (fun j => by
    simp [Visit.prefixValue,Visit.extension,F])

theorem filter_as_flat {A : Type} (p : A → Bool) (l : List A) :
    l.filter p=l.flatMap (fun x => if p x then [x] else []) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons,ih,List.flatMap_cons];split <;> simp

theorem Display.select (h : Display n s l f) (p : ∀ i, A i → Bool)
    (go : ∀ {z : Visit l → Expr},
      Ready (fun j => n j.i) z (fun j => f j.i j.a) →
      Ready (fun j => n j.i) z (fun j => s j.i) →
      Ready (fun j => n j.i) z (fun j => p j.i j.a)) :
    Display n s (fun i => (l i).filter (p i)) f := by
  have t := h.transform (fun i a => if p i a then [f i a] else [])
    (fun v ctx => (go v ctx).ite (v.cons (v.nil _)) (v.nil _))
  apply t.values.flatten.same
  intro i
  dsimp only
  rw [filter_as_flat,List.flatMap_def,List.map_flatten,List.map_map]
  congr 1;apply List.map_congr_left;intro a _
  simp only [Function.comp_apply];split <;> rfl

theorem Display.agrees (h : Display n s l f) {g : ∀ i, A i → X}
    (eq : ∀ i a, a ∈ l i → f i a=g i a) : Display n s l g :=
  h.values.same (fun i => List.map_congr_left (eq i))

end OnlineRTSP.Bit
