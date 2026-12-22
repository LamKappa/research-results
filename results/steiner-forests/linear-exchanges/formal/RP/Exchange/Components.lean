import RP.Exchange.Shape

/-! Piece labels obtained from the removed edges, and the physical read-back
of a color on these pieces. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {d b n : ℕ}
variable (R : Finset (Old d b n)) (A : Finset (Leaf d b n))

def stemTag (i : Arm d b) : ℕ → Part d b n
  | 0 => none
  | j+1 => if hj : j < n+1 then
      let e := sp i (n:=n) ⟨j,hj⟩
      if e ∈ R then some e else stemTag i j
    else stemTag i j

theorem advance (i : Arm d b) (j : Stem n) :
    stemTag R i (j.val+1) = if sp i j ∈ R then some (sp i j) else stemTag R i j.val := by
  rw [stemTag,dite_eq_left j.isLt]
theorem stemTag_local (i : Arm d b) (j : ℕ) :
    stemTag R i j = none ∨ ∃ p : Stem n, stemTag R i j = some (sp i p) ∧ sp i p ∈ R := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih =>
    by_cases h : j < n+1
    · rw [stemTag,dite_eq_left h]
      exact if he : sp i (n:=n) ⟨j,h⟩ ∈ R then
        .inr ⟨_,ite_eq_left he,he⟩ else by simpa only [ite_eq_right he] using ih
    rw [stemTag,dite_eq_right h]
    exact ih

theorem stemTag_cut (i : Arm d b) (j : ℕ) (p : Stem n) (h : p.val < j)
    (hp : sp i p ∈ R) : stemTag R i j ≠ none := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : j < n+1
    · rw [stemTag,dite_eq_left hj]
      by_cases he : sp i (n:=n) ⟨j,hj⟩ ∈ R
      · simp [he]
      have hn : p.val ≠ j := fun hj' => he ((show p = (⟨j,hj⟩ : Stem n) from Fin.ext hj') ▸ hp)
      simpa only [ite_eq_right he] using ih (by omega)
    rw [stemTag,dite_eq_right hj]
    exact ih (by omega)

def mark (x : Leaf d b n) : Part d b n :=
  if leafId x ∈ R then some (leafId x) else stemTag R x.1 ((atPos x.2).val+1)

theorem mark_local {x : Leaf d b n} {u : Old d b n} (h : mark R x = some u) :
    u.1 = x.1 ∧ u ∈ R := by
  unfold mark at h
  split at h
  next ht =>
    rw [← Option.some.inj h]
    exact ⟨rfl,ht⟩
  next =>
    rcases stemTag_local R x.1 ((atPos x.2).val+1) with he|⟨p,he,hp⟩
    · simp [he] at h
    rw [← Option.some.inj (he.symm.trans h)]
    exact ⟨rfl,hp⟩

def partOf : Part d b n → Part d b n
  | none => none
  | some (i,.inl j) => stemTag R i (j.val+1)
  | some (i,.inr t) => mark R (i,t)

theorem parent_color {α : Type} (φ : Part d b n → α) (ψ : Hub d b → α)
    {e : Old d b n} (he : e ∉ R) :
    Sum.elim (φ ∘ partOf R) ψ (node e) = Sum.elim (φ ∘ partOf R) ψ (parent e) := by
  rcases e with ⟨i,j|t⟩
  · change φ (stemTag R i (j.val+1)) = Sum.elim _ _ (up i j)
    change sp i j ∉ R at he
    rw [advance,ite_eq_right he]
    by_cases h : j.val = 0
    · rw [up,dite_eq_left h,h]
      rfl
    rw [up,dite_eq_right h]
    change _ = φ (stemTag R i (j.val-1+1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j.val)]
  · change φ (mark R (i,t)) = φ (stemTag R i ((atPos t).val+1))
    change leafId (i,t) ∉ R at he
    rw [mark,ite_eq_right he]

namespace Diagram
variable {R A} (g : Diagram d b n)
abbrev route (R : Finset (Old d b n)) (A : Finset (Leaf d b n)) :=
  g.graph.Reach (kept R A)

theorem invariant {α : Type} {χ : Vertex d b n → α}
    (hold : ∀ e ∉ R, χ (node e) = χ (parent e))
    (hnew : ∀ x ∈ A, χ (terminal x) = χ (center (g.supplier x)))
    {v w : Vertex d b n} (h : g.route R A v w) : χ v = χ w := by
  induction h with
  | refl => rfl
  | @snoc a b h step ih =>
    apply ih.trans
    obtain ⟨e,he,heq⟩ := step
    have eq : χ (g.graph.ends e).1 = χ (g.graph.ends e).2 := by
      cases e with
      | inl e => exact hold e (kept_old.mp he)
      | inr x => exact hnew x (kept_new.mp he)
    rcases heq with h'|h' <;> rw [h'] at eq
    · exact eq
    · exact eq.symm

theorem colored {α : Type} [Nonempty α] (φ : Part d b n → α)
    (ha : ∀ x ∈ A, ∀ y ∈ A, g.supplier x = g.supplier y → φ (mark R x) = φ (mark R y))
    {x y : Leaf d b n} (h : g.route R A (terminal x) (terminal y)) :
    φ (mark R x) = φ (mark R y) := by
  let ψ := fun G => if h : ∃ x ∈ A, g.supplier x = G then
      φ (mark R h.choose) else Classical.arbitrary α
  let χ : Vertex d b n → α := Sum.elim (φ ∘ partOf R) ψ
  apply g.invariant (χ:=χ) (fun e he => parent_color R φ ψ he) _ h
  intro x hx
  have hs : ∃ y ∈ A, g.supplier y = g.supplier x := ⟨x,hx,rfl⟩
  change φ (mark R x) = ψ _
  rw [show ψ (g.supplier x) = _ from dite_eq_left hs]
  exact ha _ hx _ hs.choose_spec.1 hs.choose_spec.2.symm

theorem old_step {e : Old d b n} (h : e ∉ R) : g.route R A (node e) (parent e) :=
  .snoc .refl ⟨.inl e,kept_old.mpr h,.inl rfl⟩
theorem add_step {x : Leaf d b n} (h : x ∈ A) : g.route R A (terminal x) (center (g.supplier x)) :=
  .snoc .refl ⟨.inr x,kept_new.mpr h,.inl rfl⟩

theorem reverse {u v : Vertex d b n} (h : g.route R A u v) : g.route R A v u := by
  induction h with
  | refl => exact .refl
  | snoc _ step ih => exact Research.PhysicalGraph.Reach.trans g.graph (.snoc .refl (g.graph.adj_symm step)) ih

theorem spine_root {i : Arm d b} (ht : ∀ v, (i,v) ∉ R) (j : Stem n) :
    g.route R A (node (sp i j)) root := by
  induction j using Fin.induction with
  | zero =>
    exact (g.old_step (A:=A) (e:=sp i 0) (ht _))
  | succ j ih =>
    have h := g.old_step (A:=A) (e:=sp i j.succ) (ht _)
    have he : parent (sp i j.succ) = node (sp i j.castSucc) := by
      simp [parent,sp,up]
      rfl
    rw [he] at h
    exact Research.PhysicalGraph.Reach.trans _ h ih

theorem arm_root {i : Arm d b} (ht : ∀ v, (i,v) ∉ R) (t : Tip n) :
    g.route R A (terminal (i,t)) root :=
  Research.PhysicalGraph.Reach.trans _ (g.old_step (A:=A) (e:=leafId (i,t)) (ht _)) (g.spine_root ht (atPos t))

theorem old_all (x y : Leaf d b n) : g.route ∅ ∅ (terminal x) (terminal y) :=
  Research.PhysicalGraph.Reach.trans _ (g.arm_root (R:=∅) (i:=x.1) (fun _ => notMem_empty _) x.2)
    (g.reverse (g.arm_root (R:=∅) (i:=y.1) (fun _ => notMem_empty _) y.2))
theorem all_stars : Required g univ univ := by
  rintro _ _ ⟨x,y,rfl,rfl,hxy⟩
  have h := g.add_step (R:=univ) (mem_univ x)
  rw [hxy] at h
  exact Research.PhysicalGraph.Reach.trans _ h (g.reverse (g.add_step (mem_univ y)))

end Diagram
end
end Exchange
