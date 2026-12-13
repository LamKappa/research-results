import Steiner.Language

/-!
# Compiling right folds with their live registers

A fold step is compiled once in the scope of actual suffixes. The
input to its code contains exactly the original environment, the head
element, and the result of the tail fold. No suffix, proof, or index
is supplied to the program. The run bound below includes all copying
done by Code.spine and Code.run.
-/

namespace KSum.BT

theorem size_suffix {A : Type} [Enc A] {s l : List A} (h : s <:+ l) :
    size s ≤ size l := by
  obtain ⟨u, rfl⟩ := h
  have ha := size_append u s
  have hu : 2 ≤ size u := D.two_le_width _
  omega

theorem size_prefix {A : Type} [Enc A] {s l : List A} (h : s <+: l) :
    size s ≤ size l := by
  obtain ⟨u, rfl⟩ := h
  have ha := size_append s u
  have hu : 2 ≤ size u := D.two_le_width _
  omega

namespace Lists

theorem spine {A B : Type} [Enc A] [Enc B] (p : Code) (env : D)
    (xs : List A) (z : B) (f : A → B → B) (cap gas : ℕ)
    (hcap : ∀ s, s <:+ xs → size (s.foldr f z) ≤ cap)
    (call : ∀ x s, x :: s <:+ xs →
      (p.run (.pair env (.pair (put x) (put (s.foldr f z))))).1 = put (f x (s.foldr f z)) ∧
      (p.run (.pair env (.pair (put x) (put (s.foldr f z))))).2 ≤ gas) :
    (Code.spine p.run env (put z) (put xs)).1 = put (xs.foldr f z) ∧
    (Code.spine p.run env (put z) (put xs)).2 ≤
      (xs.length + 1) * (5 + env.width + size z + size xs + cap + gas) := by
  let rate := 5 + env.width + size z + size xs + cap + gas
  have accounting (s : List A) (hs : s <:+ xs) :
      gas + (1 + (D.pair env (.pair (put z) (put s))).width +
        (put (s.foldr f z)).width) ≤ rate := by
    have h₁ := size_suffix hs
    have h₂ := hcap s hs
    dsimp only [rate]
    rw [D.width_pair, D.width_pair]
    unfold size at *
    omega
  have go (s : List A) (hs : s <:+ xs) :
      (Code.spine p.run env (put z) (put s)).1 = put (s.foldr f z) ∧
      (Code.spine p.run env (put z) (put s)).2 ≤ (s.length + 1) * rate := by
    induction s with
    | nil =>
      refine ⟨rfl, ?_⟩
      rw [List.length_nil, Nat.zero_add, Nat.one_mul]
      exact (Nat.add_le_add_right (Nat.zero_le gas) _).trans (accounting [] hs)
    | cons x s ih =>
      obtain ⟨output, paid⟩ := ih ((List.suffix_cons x s).trans hs)
      obtain ⟨val, time⟩ := call x s hs
      have code : put (x :: s) = D.pair (put x) (put s) := rfl
      rw [code, Code.spine]
      simp only [Code.pass, output, val, List.foldr_cons]
      refine ⟨trivial, ?_⟩
      rw [List.length_cons, Nat.succ_mul, Nat.add_assoc]
      exact Nat.add_le_add paid ((Nat.add_le_add_right time _).trans (accounting (x :: s) hs))
  exact go xs ⟨[], rfl⟩

structure Cursor {Γ : Scope} {A : Γ.I → Type} (l : ∀ i, List (A i)) where
  i : Γ.I
  x : A i
  tail : List (A i)
  pos : x :: tail <:+ l i

namespace Cursor
variable {Γ : Scope} {A : Γ.I → Type} {l : ∀ i, List (A i)}

theorem mem (s : Cursor (Γ := Γ) l) : s.x ∈ l s.i := s.pos.subset List.mem_cons_self

theorem suffix (s : Cursor (Γ := Γ) l) : s.tail <:+ l s.i :=
  (List.suffix_cons _ _).trans s.pos

end Cursor
end Lists

namespace Fast

variable {Γ : Scope} {A B : Γ.I → Type} [∀ i, Enc (A i)] [∀ i, Enc (B i)]
    {l : ∀ i, List (A i)} {z : ∀ i, B i}

theorem listLength (hl : Fast Γ l) : Small Γ (fun i => (l i).length) :=
  hl.space.mono fun _ => size_length _

/-- Sufficient space bound for a general fold. It refers only to
semantic results on suffixes, and not to the cost of computing them. -/
def SuffixBound (Γ : Scope) {A B : Γ.I → Type} [∀ i, Enc (B i)]
    (l : ∀ i, List (A i)) (z : ∀ i, B i) (f : ∀ i, A i → B i → B i) :=
  ∃ m, Small Γ m ∧ ∀ i s, s <:+ l i → size (s.foldr (f i) (z i)) ≤ m i

theorem foldr (hl : Fast Γ l) (hz : Fast Γ z) (f : ∀ i, A i → B i → B i)
    (space : SuffixBound Γ l z f)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)) (r : ∀ i, B (u i)),
      Fast Δ x → Fast Δ r → (∀ i, x i ∈ l (u i)) →
      (∀ i, ∃ s, x i :: s <:+ l (u i) ∧ r i = s.foldr (f (u i)) (z (u i))) →
      Fast Δ (fun i => f (u i) (x i) (r i))) :
    Fast Γ (fun i => (l i).foldr (f i) (z i)) := by
  obtain ⟨m, small, bound⟩ := space
  let I := Lists.Cursor (Γ := Γ) l
  let atI : I → Γ.I := fun s => s.i
  let x : ∀ s : I, A (atI s) := fun s => s.x
  let r : ∀ s : I, B (atI s) := fun s => s.tail.foldr (f s.i) (z s.i)
  let Δ : Scope := {
    I := I
    n := fun s => Γ.n (atI s)
    input := fun s => .pair (Γ.input (atI s)) (.pair (put (x s)) (put (r s)))
    space := by
      have base : Poly (fun s => Γ.n (atI s)) (fun s => Γ.n (atI s)) := Poly.base
      have sx : Poly (fun s => Γ.n (atI s)) (fun s => size (x s)) :=
        (hl.space.lift atI base).mono (fun s => size_mem s.mem)
      have sr : Poly (fun s => Γ.n (atI s)) (fun s => size (r s)) :=
        (small.lift atI base).mono (fun s => bound _ _ s.suffix)
      exact ((Poly.const 2).add (Γ.space.lift atI base)).add (((Poly.const 2).add sx).add sr) }
  let u : Sub Δ Γ := ⟨atI, Poly.base, (Raw.input Δ).atom .fst⟩
  have hx : Fast Δ x := ((Raw.input Δ).atom .snd).atom .fst
  have hr : Fast Δ r := ((Raw.input Δ).atom .snd).atom .snd
  obtain ⟨body, ok, d, time⟩ := step u x r hx hr (fun s => s.mem)
    (fun s => ⟨s.tail, s.pos, rfl⟩)
  let rate (i : Γ.I) := 5 + (Γ.input i).width + size (z i) + size (l i) + m i + (Γ.n i + 2)^d
  have smallRate : Small Γ rate :=
    (((((Poly.const 5).add Γ.space).add hz.space).add hl.space).add small).add
      ((Poly.base.plus 2).pow d)
  let ys (i : Γ.I) := Code.spine body.run (Γ.input i) (put (z i)) (put (l i))
  have spec (i : Γ.I) : (ys i).1 = put ((l i).foldr (f i) (z i)) ∧
      (ys i).2 ≤ ((l i).length + 1) * rate i :=
    Lists.spine body (Γ.input i) (l i) (z i) (f i) (m i) ((Γ.n i + 2)^d) (bound i)
      (fun y s hs => ⟨ok ⟨i, y, s, hs⟩, time ⟨i, y, s, hs⟩⟩)
  let reg (i : Γ.I) := D.pair (Γ.input i) (.pair (put (z i)) (put (l i)))
  have regs : Raw Γ reg := (Raw.input Γ).both (hz.raw.both hl.raw)
  let Θ : Scope := ⟨Γ.I, Γ.n, reg, regs.space⟩
  let fromInput : Sub Γ Θ := ⟨id, Poly.base, regs⟩
  have spent : Small Γ (fun i => (ys i).2) :=
    ((hl.listLength.plus 1).mul smallRate).mono fun i => (spec i).2
  have out : Small Γ (fun i => (ys i).1.width) := by
    refine small.mono ?_
    intro i
    rw [(spec i).1]
    exact bound i _ ⟨[], rfl⟩
  have main : Raw Θ (fun i => put ((l i).foldr (f i) (z i))) :=
    ⟨.fold body, fun i => (spec i).1, spent.add (((Poly.const 1).add regs.space).add out)⟩
  exact main.via fromInput

end Fast
end KSum.BT

/-! Uniform element computations and polynomial-time list construction. -/

namespace KSum.BT.Fast

variable {Γ : Scope} {A B : Γ.I → Type} [∀ i, Enc (A i)] [∀ i, Enc (B i)]
    {l : ∀ i, List (A i)} {r : ∀ i, List (A i)}

/-- The output width over *all* elements is bounded by one polynomial.
We instantiate the element program on a scope whose input consists only
of the original environment and one actual element. -/
theorem pointwiseSize (hl : Fast Γ l) (f : ∀ i, A i → B i)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    ∃ m, Small Γ m ∧ ∀ i, ∀ x ∈ l i, size (f i x) ≤ m i := by
  let I := Σ i : Γ.I, {x : A i // x ∈ l i}
  let atI := fun z : I => z.1
  let x : ∀ z : I, A (atI z) := fun z => z.2.1
  let Δ : Scope := {
    I := I
    n := fun z => Γ.n (atI z)
    input := fun z => .pair (Γ.input (atI z)) (put (x z))
    space := by
      have same : Poly (fun z => Γ.n (atI z)) (fun z => Γ.n (atI z)) := Poly.base
      have sx : Poly (fun z => Γ.n (atI z)) (fun z => size (x z)) :=
        (hl.space.lift atI same).mono fun z => size_mem z.2.2
      exact ((Poly.const 2).add (Γ.space.lift atI same)).add sx }
  let u : Sub Δ Γ := ⟨atI, Poly.base, (Raw.input Δ).atom .fst⟩
  have hx : Fast Δ x := (Raw.input Δ).atom .snd
  obtain ⟨d, hd⟩ := (step u x hx (fun z => z.2.2)).space
  exact ⟨_, (Poly.base.plus 2).pow d, fun i y hy => hd ⟨i, y, hy⟩⟩

theorem map (hl : Fast Γ l) (f : ∀ i, A i → B i)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).map (f i)) := by
  obtain ⟨m, hm, bound⟩ := hl.pointwiseSize f step
  let g := fun (i : Γ.I) (x : A i) (ys : List (B i)) => f i x :: ys
  have cap : SuffixBound Γ l (fun _ => []) g := by
    refine ⟨_, (hl.listLength.mul ((Poly.const 2).add hm)).plus 2, ?_⟩
    intro i s hs
    change size (List.foldr (fun x ys => f i x :: ys) [] s) ≤ _
    rw [← List.map_eq_foldr]
    apply (size_list _ (m i) ?_).trans
    · rw [List.length_map]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs.length_le) _
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact bound i x (hs.subset hx)
  exact (hl.foldr Fast.nil g cap
    (fun u x _ hx hr mem _ => (step u x hx mem).cons hr)).congr
      (fun i => List.map_eq_foldr.symm)

theorem append (hl : Fast Γ l) (hr : Fast Γ r) :
    Fast Γ (fun i => l i ++ r i) := by
  let g := fun (i : Γ.I) (x : A i) (ys : List (A i)) => x :: ys
  have app (i : Γ.I) (s : List (A i)) : s.foldr (g i) (r i) = s ++ r i := by
    induction s with
    | nil => rfl
    | cons x s ih => simp only [List.foldr_cons, ih, List.cons_append]; rfl
  have cap : SuffixBound Γ l r g := by
    refine ⟨_, hl.space.add hr.space, ?_⟩
    intro i s hs
    rw [app]
    have := size_append s (r i)
    have := size_suffix hs
    omega
  exact (hl.foldr hr g cap (fun _ _ _ hx hy _ _ => hx.cons hy)).congr
    (fun i => app i (l i))

private theorem flat_size {X Y : Type} [Enc Y] (s : List X) (f : X → List Y) (m : ℕ)
    (small : ∀ x ∈ s, size (f x) ≤ m) : size (s.flatMap f) ≤ s.length * m + 2 := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have a := ih (fun y hy => small y (List.mem_cons_of_mem _ hy))
    have b := small x List.mem_cons_self
    have e := size_append (f x) (xs.flatMap f)
    rw [List.flatMap_cons, List.length_cons, Nat.succ_mul]
    omega

theorem flatMap (hl : Fast Γ l) (f : ∀ i, A i → List (B i))
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).flatMap (f i)) := by
  obtain ⟨m, hm, bound⟩ := hl.pointwiseSize f step
  let g := fun (i : Γ.I) (x : A i) (ys : List (B i)) => f i x ++ ys
  have eq (i : Γ.I) (s : List (A i)) : s.foldr (g i) [] = s.flatMap (f i) := by
    induction s with
    | nil => rfl
    | cons x s ih => simp only [List.foldr_cons, ih, List.flatMap_cons]; rfl
  have cap : SuffixBound Γ l (fun _ => []) g := by
    refine ⟨_, (hl.listLength.mul hm).plus 2, ?_⟩
    intro i s hs
    rw [eq]
    exact (flat_size s _ (m i) (fun x hx => bound i x (hs.subset hx))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs.length_le) _)
  exact (hl.foldr Fast.nil g cap
    (fun u x _ hx hr mem _ => (step u x hx mem).append hr)).congr
      (fun i => eq i _)

theorem flatten {xs : ∀ i, List (List (A i))} (h : Fast Γ xs) :
    Fast Γ (fun i => (xs i).flatten) :=
  (h.flatMap (fun _ => id) (fun _ _ hx _ => hx)).congr (fun _ => List.flatten_eq_flatMap.symm)

end KSum.BT.Fast

/-! Usual list operations. All output and accumulator space bounds in
this module follow from the inputs and the supplied element programs. -/

namespace KSum.BT

theorem size_reverse {A : Type} [Enc A] (l : List A) : size l.reverse = size l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e := size_append xs.reverse [x]
    rw [size_cons, size_nil, ih] at e
    rw [List.reverse_cons, size_cons]
    omega

namespace Fast

variable {Γ : Scope} {A B : Γ.I → Type} [∀ i, Enc (A i)] [∀ i, Enc (B i)]
    {l : ∀ i, List (A i)} {r : ∀ i, List (B i)}

theorem singleton {x : ∀ i, A i} (hx : Fast Γ x) : Fast Γ (fun i => [x i]) :=
  hx.cons Fast.nil

private theorem branchBool {b : Γ.I → Bool} {f g : ∀ i, A i}
    (hb : Fast Γ b) (hf : Fast Γ f) (hg : Fast Γ g) :
    Fast Γ (fun i => if b i then f i else g i) :=
  Fast.ite (p := fun i => b i = true) (hb.congr fun i => by simp) hf hg

theorem length (hl : Fast Γ l) : Fast Γ (fun i => (l i).length) := by
  let f := fun (i : Γ.I) (_ : A i) (n : ℕ) => n + 1
  have eq (i : Γ.I) (s : List (A i)) : s.foldr (f i) 0 = s.length := by
    induction s with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons, ih]; rfl
  have cap : SuffixBound Γ l (fun _ => 0) f := by
    refine ⟨_, (Poly.const 3).add ((hl.listLength.plus 1).scale 2), ?_⟩
    intro i s hs
    rw [eq, size_nat]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((bitLength_le _).trans (Nat.add_le_add_right hs.length_le _))) _
  apply (hl.foldr (Fast.const 0) f cap ?_).congr (fun i => eq i _)
  intro Δ u x n _ hn _ _
  apply ((hn.pair (Fast.const (1 : ℕ))).raw.atom (.natural .add)).congr
  intro i
  change D.nat (WordOps.runNat .add (n i) 1).1 = D.nat (n i + 1)
  exact congrArg D.nat (WordOps.runNat_fst .add _ _)

theorem reverse (hl : Fast Γ l) : Fast Γ (fun i => (l i).reverse) := by
  let f := fun (i : Γ.I) (x : A i) (s : List (A i)) => s ++ [x]
  have eq (i : Γ.I) (s : List (A i)) : s.foldr (f i) [] = s.reverse := by
    induction s with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons, ih, List.reverse_cons]
  have cap : SuffixBound Γ l (fun _ => []) f := by
    refine ⟨_, hl.space, ?_⟩
    intro i s hs
    rw [eq, size_reverse]
    exact size_suffix hs
  exact (hl.foldr Fast.nil f cap (fun _ _ _ hx hr _ _ => hr.append hx.singleton)).congr
    (fun i => eq i _)

theorem filterMap (hl : Fast Γ l) (f : ∀ i, A i → Option (B i))
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).filterMap (f i)) := by
  let g := fun (i : Γ.I) (x : A i) => (f i x).toList
  have eq (i : Γ.I) (s : List (A i)) : s.flatMap (g i) = s.filterMap (f i) := by
    induction s with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, ih, List.filterMap_cons]
      dsimp only [g]
      cases f i x <;> rfl
  apply (hl.flatMap g ?_).congr (fun i => eq i _)
  intro Δ u x hx mem
  apply (step u x hx mem).of_put
  intro i
  dsimp only [g]
  cases f (u i) (x i) <;> rfl

theorem filter (hl : Fast Γ l) (f : ∀ i, A i → Bool)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).filter (f i)) := by
  let g := fun (i : Γ.I) (x : A i) => if f i x then [x] else []
  have eq (i : Γ.I) (s : List (A i)) : s.flatMap (g i) = s.filter (f i) := by
    induction s with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, ih]; cases e : f i x <;> simp [g, e]
  exact (hl.flatMap g (fun u x hx mem =>
    branchBool (step u x hx mem) hx.singleton Fast.nil)).congr (fun i => eq i _)

theorem all (hl : Fast Γ l) (f : ∀ i, A i → Bool)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).all (f i)) := by
  let g := fun (i : Γ.I) (x : A i) (r : Bool) => if f i x then r else false
  have eq (i : Γ.I) (s : List (A i)) : s.foldr (g i) true = s.all (f i) := by
    induction s with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldr_cons, ih, List.all_cons]
      dsimp only [g]
      cases f i x <;> rfl
  have cap : SuffixBound Γ l (fun _ => true) g :=
    ⟨_, Poly.const 6, fun _ _ _ => D.width_flag _⟩
  exact (hl.foldr (Fast.const true) g cap (fun u x _ hx hr mem _ =>
    branchBool (step u x hx mem) hr (Fast.const false))).congr (fun i => eq i _)

theorem any (hl : Fast Γ l) (f : ∀ i, A i → Bool)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).any (f i)) := by
  let g := fun (i : Γ.I) (x : A i) (r : Bool) => if f i x then true else r
  have eq (i : Γ.I) (s : List (A i)) : s.foldr (g i) false = s.any (f i) := by
    induction s with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldr_cons, ih, List.any_cons]
      dsimp only [g]
      cases f i x <;> rfl
  have cap : SuffixBound Γ l (fun _ => false) g :=
    ⟨_, Poly.const 6, fun _ _ _ => D.width_flag _⟩
  exact (hl.foldr (Fast.const false) g cap (fun u x _ hx hr mem _ =>
    branchBool (step u x hx mem) (Fast.const true) hr)).congr (fun i => eq i _)

theorem mem [∀ i, DecidableEq (A i)] {x : ∀ i, A i}
    (hl : Fast Γ l) (hx : Fast Γ x) : Fast Γ (fun i => decide (x i ∈ l i)) := by
  apply (hl.any (fun i v => decide (x i = v)) (fun u _ hv _ => (hx.via u).eq hv)).congr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp

theorem contains [∀ i, BEq (A i)] [∀ i, LawfulBEq (A i)] {x : ∀ i, A i}
    (hl : Fast Γ l) (hx : Fast Γ x) : Fast Γ (fun i => (l i).contains (x i)) := by
  apply (hl.any (fun i v => x i == v) ?_).congr
  · intro i
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]
  · intro Δ u v hv _
    apply (((hx.via u).pair hv).raw.atom .same).congr
    intro i
    change D.flag (decide ((put (x (u i))).tape = (put (v i)).tape)) =
      D.flag (x (u i) == v i)
    apply congrArg D.flag
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, D.tape_injective.eq_iff, Enc.inj.eq_iff, beq_iff_eq]

theorem product (hl : Fast Γ l) (hr : Fast Γ r) :
    Fast Γ (fun i => (l i).product (r i)) := by
  let g := fun (i : Γ.I) (x : A i) => (r i).map (fun y => (x,y))
  have eq (i : Γ.I) (s : List (A i)) : s.flatMap (g i) = s.product (r i) := by
    induction s with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, ih]; exact (List.product_cons _ _ _).symm
  apply (hl.flatMap g ?_).congr (fun i => eq i _)
  intro Δ u x hx _
  exact (hr.via u).map (fun i y => (x i, y)) (fun v _ hy _ => (hx.via v).pair hy)

end Fast
end KSum.BT

/-!
# Left folds, queries, and deduplication

Left folds compile via reversal followed by the checked right-fold
interpreter. Prefix assertions therefore concern exactly the original
order. Sublist operations charge the actual encodings, not unit costs
per element.
-/

namespace KSum.BT

theorem size_sublist {A : Type} [Enc A] {s l : List A} (h : s.Sublist l) :
    size s ≤ size l := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [size_cons]; omega
  | cons_cons a _ ih => rw [size_cons, size_cons]; omega

namespace Fast
variable {Γ : Scope} {A B : Γ.I → Type} [∀ i, Enc (A i)] [∀ i, Enc (B i)]
    {l : ∀ i, List (A i)} {z : ∀ i, B i}

def PrefixBound (Γ : Scope) {A B : Γ.I → Type} [∀ i, Enc (B i)]
    (l : ∀ i, List (A i)) (z : ∀ i, B i) (f : ∀ i, B i → A i → B i) :=
  ∃ m, Small Γ m ∧ ∀ i s, s <+: l i → size (s.foldl (f i) (z i)) ≤ m i

theorem foldl (hl : Fast Γ l) (hz : Fast Γ z) (f : ∀ i, B i → A i → B i)
    (space : PrefixBound Γ l z f)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (r : ∀ i, B (u i)) (x : ∀ i, A (u i)),
      Fast Δ r → Fast Δ x → (∀ i, x i ∈ l (u i)) →
      (∀ i, ∃ s : List (A (u i)), s ++ [x i] <+: l (u i) ∧ r i = s.foldl (f (u i)) (z (u i))) →
      Fast Δ (fun i => f (u i) (r i) (x i))) :
    Fast Γ (fun i => (l i).foldl (f i) (z i)) := by
  let g := fun (i : Γ.I) (x : A i) (v : B i) => f i v x
  have sb : SuffixBound Γ (fun i => (l i).reverse) z g := by
    obtain ⟨m, small, bound⟩ := space
    refine ⟨m, small, ?_⟩
    intro i s hs
    rw [List.foldr_eq_foldl_reverse]
    exact bound i s.reverse (by simpa only [List.reverse_reverse] using hs.reverse)
  apply (hl.reverse.foldr hz g sb ?_).congr (fun _ => List.foldl_eq_foldr_reverse.symm)
  intro Δ u x r hx hr hm pos
  refine step u r x hr hx (fun i => List.mem_reverse.mp (hm i)) ?_
  intro i
  obtain ⟨s, hs, hs'⟩ := pos i
  refine ⟨s.reverse, ?_, hs'.trans List.foldr_eq_foldl_reverse⟩
  simpa only [List.reverse_reverse, List.reverse_cons] using hs.reverse

theorem tail (hl : Fast Γ l) : Fast Γ (fun i => (l i).tail) := by
  apply (hl.raw.atom .snd).congr
  intro i
  change (put (l i)).tail = put (l i).tail
  cases l i <;> rfl

theorem head? (hl : Fast Γ l) : Fast Γ (fun i => (l i).head?) := by
  let f := fun (i : Γ.I) (x : A i) (_ : Option (A i)) => Option.some x
  have eq (i : Γ.I) (ys : List (A i)) :
      ys.foldr (f i) Option.none = ys.head? := by cases ys <;> rfl
  have cap : SuffixBound Γ l (fun _ => Option.none) f := by
    refine ⟨_, hl.space.plus 4, ?_⟩
    intro i s hs
    rw [eq]
    cases s with
    | nil => simp
    | cons x s =>
      rw [List.head?_cons, size_some]
      have h : x ∈ l i := hs.subset List.mem_cons_self
      have := size_mem h
      omega
  exact (hl.foldr Fast.none f cap (fun _ _ _ hx _ _ _ => hx.some)).congr (fun i => eq i _)

theorem isEmpty (hl : Fast Γ l) : Fast Γ (fun i => (l i).isEmpty) := by
  apply (hl.length.eq (Fast.const (0 : ℕ))).congr
  intro i
  exact Bool.eq_iff_iff.mpr (by simp)

theorem countP (hl : Fast Γ l) (f : ∀ i, A i → Bool)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).countP (f i)) :=
  (hl.filter f step).length.congr (fun _ => List.countP_eq_length_filter.symm)

theorem find? (hl : Fast Γ l) (f : ∀ i, A i → Bool)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).find? (f i)) := by
  apply (hl.filter f step).head?.congr
  intro i
  induction l i with
  | nil => rfl
  | cons x s ih =>
    rw [List.filter_cons, List.find?_cons]
    cases f i x
    · exact ih
    · rfl

theorem dedup [∀ i, DecidableEq (A i)] (hl : Fast Γ l) :
    Fast Γ (fun i => (l i).dedup) := by
  let f := fun (i : Γ.I) (x : A i) (s : List (A i)) => if x ∈ s then s else x :: s
  have eq (i : Γ.I) (s : List (A i)) : s.foldr (f i) [] = s.dedup := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      rw [List.foldr_cons, ih, List.dedup_cons]
      simp only [f, List.mem_dedup]
  have cap : SuffixBound Γ l (fun _ => []) f := by
    refine ⟨_, hl.space, ?_⟩
    intro i s hs
    rw [eq]
    exact (size_sublist s.dedup_sublist).trans (size_suffix hs)
  exact (hl.foldr Fast.nil f cap
    (fun _ _ _ hx hr _ _ => Fast.ite (hr.mem hx) hr (hx.cons hr))).congr (fun i => eq i _)

end Fast
end KSum.BT

namespace KSum.BT

theorem put_map {A B : Type} [Enc A] [Enc B] {l : List A} {f : A → B}
    (h : ∀ x ∈ l, put (f x) = put x) : put (l.map f) = put l := by
  change encodeList _ = encodeList _
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,encodeList,encodeList,h _ List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem x ha))]

theorem put_finRange (n : ℕ) : put (List.finRange n) = put (List.range n) := by
  have h : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [← h,put_map (f := @Fin.val n) (fun _ _ => rfl)]

namespace Fast

variable {Γ : Scope} {n : Γ.I → ℕ}

theorem pow2 (h : Fast Γ n) (s : Small Γ n) : Fast Γ (fun i => 2 ^ n i) := by
  refine h.iter s (fun _ j => 2 ^ j) (const 1) ?_ ?_
  · refine ⟨_, (Poly.const 3).add ((s.plus 1).scale 2), fun i j hj => ?_⟩
    simp only [size_nat,Bits.bitLength,Nat.log2_two_pow]; omega
  · intro Δ u j _ _ z
    exact (z.nmul (const 2)).congr fun _ => (pow_succ _ _).symm

theorem range (h : Fast Γ n) (s : Small Γ n) :
    Fast Γ (fun i => List.range (n i)) := by
  refine h.iter s (fun _ => List.range) Fast.nil ?_ ?_
  · refine ⟨_,(s.mul ((Poly.const 2).add ((Poly.const 5).add (s.scale 2)))).plus 2,?_⟩
    intro i j hj
    refine (size_list _ (5+2*n i) (fun x hx =>
      Iter.size_index ((List.mem_range.mp hx).le.trans hj))).trans ?_
    rw [List.length_range]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _
  · intro Δ u j hj _ z
    exact (z.append hj.singleton).congr fun _ => List.range_succ.symm

theorem finRange (h : Fast Γ n) (s : Small Γ n) :
    Fast Γ (fun i => List.finRange (n i)) :=
  (h.range s).of_put fun _ => (put_finRange _).symm

theorem ofFn {A : Γ.I → Type} [∀ i, Enc (A i)] (h : Fast Γ n) (s : Small Γ n)
    (f : ∀ i, Fin (n i) → A i)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (j : ∀ i, Fin (n (u i))),
      Fast Δ j → Fast Δ (fun i => f (u i) (j i))) :
    Fast Γ (fun i => List.ofFn (f i)) :=
  ((h.finRange s).map f (fun u j hj _ => step u j hj)).congr fun _ => List.ofFn_eq_map.symm
end Fast
end KSum.BT
