import Steiner.Lists
import Steiner.Sizes

/-!
# Compiling the stable sort used by the algorithms

Use two filters to insert before the first element with an equal or
greater key. The proof identifies the resulting list with mergeSort,
including ties. Transitivity and totality are needed only on the input
list; no global ordering of unreachable elements is assumed.
-/

namespace KSum.BT

theorem size_list_eq {A : Type} [Enc A] (l : List A) :
    size l = 2 + (l.map (fun x => 2 + size x)).sum := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [size_cons, ih, List.map_cons, List.sum_cons]
    omega

theorem size_perm {A : Type} [Enc A] {l t : List A} (h : l.Perm t) : size l = size t := by
  rw [size_list_eq, size_list_eq t, (h.map (fun x => 2 + size x)).sum_eq]

namespace Lists
variable {A : Type}

def slide (r : A → A → Bool) (x : A) (t : List A) :=
  t.filter (fun y => !(r x y)) ++ x :: t.filter (r x)

private theorem stable {r : A → A → Bool}
    (trans : ∀ x y z, r x y = true → r y z = true → r x z = true)
    (total : ∀ x y, (r x y || r y x) = true) (s : List A) :
    s.foldr (slide r) [] = s.mergeSort r := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨u, v, hx, hs, left⟩ := List.mergeSort_cons trans total x xs
    have pair := List.pairwise_mergeSort trans total (x :: xs)
    rw [hx, List.pairwise_append, List.pairwise_cons] at pair
    have right : ∀ y ∈ v, r x y = true := pair.2.1.1
    have nl : u.filter (r x) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy e => by simpa [e] using left y hy)
    have nr : v.filter (fun y => !(r x y)) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy => by simp [right y hy])
    rw [List.foldr_cons, ih, hx, hs, slide, List.filter_append, List.filter_append,
      nr, nl, List.filter_eq_self.mpr left, List.filter_eq_self.mpr right,
      List.append_nil, List.nil_append]

theorem stable_on {r : A → A → Bool} (s : List A)
    (trans : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, r x y = true → r y z = true → r x z = true)
    (total : ∀ x ∈ s, ∀ y ∈ s, (r x y || r y x) = true) :
    s.foldr (slide r) [] = s.mergeSort r := by
  let B := {x // x ∈ s}
  let cmp : B → B → Bool := fun x y => r x.1 y.1
  have commute (t : List B) :
      (t.foldr (slide cmp) []).map Subtype.val =
        (t.map Subtype.val).foldr (slide r) [] := by
    induction t with
    | nil => rfl
    | cons x t ih =>
      rw [List.foldr_cons, List.map_cons, List.foldr_cons, ← ih, slide, slide,
        List.map_append, List.map_cons, List.filter_map, List.filter_map]
      rfl
  have eq := stable (r := cmp)
    (fun x y z => trans x x.2 y y.2 z z.2)
    (fun x y => total x x.2 y y.2) s.attach
  have both := commute s.attach
  rw [eq, List.map_mergeSort (s := r) (fun _ _ _ _ => rfl), List.attach_map_subtype_val] at both
  exact both.symm

end Lists

namespace Fast

variable {Γ : Scope} {A : Γ.I → Type} [∀ i, Enc (A i)] {l : ∀ i, List (A i)}

/-- The comparison program sees only actual elements. Equal keys are
kept in their original order, even for different represented elements. -/
theorem mergeSort (hl : Fast Γ l) (r : ∀ i, A i → A i → Bool)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x y : ∀ i, A (u i)),
      Fast Δ x → Fast Δ y → (∀ i, x i ∈ l (u i)) → (∀ i, y i ∈ l (u i)) →
      Fast Δ (fun i => r (u i) (x i) (y i)))
    (trans : ∀ i, ∀ x ∈ l i, ∀ y ∈ l i, ∀ z ∈ l i,
      r i x y = true → r i y z = true → r i x z = true)
    (total : ∀ i, ∀ x ∈ l i, ∀ y ∈ l i, (r i x y || r i y x) = true) :
    Fast Γ (fun i => (l i).mergeSort (r i)) := by
  let g := fun i => Lists.slide (r i)
  have stable (i : Γ.I) (s : List (A i)) (hs : s ⊆ l i) :
      s.foldr (g i) [] = s.mergeSort (r i) :=
    Lists.stable_on s (fun x hx y hy z hz => trans i x (hs hx) y (hs hy) z (hs hz))
      (fun x hx y hy => total i x (hs hx) y (hs hy))
  have cap : SuffixBound Γ l (fun _ => []) g := by
    refine ⟨_, hl.space, ?_⟩
    intro i s hs
    rw [stable i s hs.subset, size_perm (List.mergeSort_perm _ _)]
    exact size_suffix hs
  apply (hl.foldr Fast.nil g cap ?_).congr (fun i => stable i _ (fun _ h => h))
  intro Δ u x t hx ht mx pos
  have subset (i : Δ.I) : t i ⊆ l (u i) := by
    obtain ⟨s, hs, he⟩ := pos i
    have sub := ((List.suffix_cons _ _).trans hs).subset
    rw [he, stable _ _ sub]
    exact fun _ hm => sub (List.mem_mergeSort.mp hm)
  have cmp {Θ : Scope} (v : Sub Θ Δ) (y : ∀ i, A (u (v i)))
      (hy : Fast Θ y) (my : ∀ i, y i ∈ t (v i)) :
      Fast Θ (fun i => r (u (v i)) (x (v i)) (y i)) :=
    step (u.comp v) _ _ (hx.via v) hy (fun i => mx (v i))
      (fun i => subset (v i) (my i))
  exact (ht.filter (fun i y => !(r (u i) (x i) y))
    (fun v y hy my => (cmp v y hy my).bnot)).append
      (hx.cons (ht.filter (fun i => r (u i) (x i)) cmp))

end Fast
end KSum.BT

/-! Exact folds for argmin, argmax and the stable minimum with a seed.
Scores need only be evaluated on actual candidates. -/

namespace KSum.BT

namespace Lists

theorem argAux_mem {A : Type} (r : A → A → Prop) [DecidableRel r]
    (s : List A) (a : Option A) (x : A) (h : s.foldl (List.argAux r) a = some x) :
    a = some x ∨ x ∈ s := by
  induction s generalizing a with
  | nil => exact Or.inl h
  | cons y t ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with he | hm
    · cases a with
      | none =>
        have eq : y = x := Option.some.inj he
        exact Or.inr (List.mem_cons.mpr (Or.inl eq.symm))
      | some z =>
        change (if r y z then some y else some z) = some x at he
        split at he
        · exact Or.inr (List.mem_cons.mpr (Or.inl (Option.some.inj he).symm))
        · exact Or.inl he
    · exact Or.inr (List.mem_cons_of_mem _ hm)

theorem seeded {A : Type} (f : A → ℚ) (b : A) (s : List A) :
    s.foldl (fun a x => if f x < f a then x else a) b = Best.choose f b s := by
  induction s generalizing b with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, Best.choose, ih]

end Lists

namespace Fast

variable {Γ : Scope} {A : Γ.I → Type} [∀ i, Enc (A i)] {l : ∀ i, List (A i)}

/-- A comparison on two members of the list suffices even for scores
in an abstract preordered type. -/
theorem argBy (hl : Fast Γ l) (r : ∀ i, A i → A i → Prop) [dr : ∀ i, DecidableRel (r i)]
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x y : ∀ i, A (u i)),
      Fast Δ x → Fast Δ y → (∀ i, x i ∈ l (u i)) → (∀ i, y i ∈ l (u i)) →
      Fast Δ (fun i => decide (r (u i) (x i) (y i)))) :
    Fast Γ (fun i => (l i).foldl (List.argAux (r i)) Option.none) := by
  let g := fun i => List.argAux (r i)
  have old (i : Γ.I) (s : List (A i)) (hs : s ⊆ l i) (x : A i)
      (hx : s.foldl (g i) Option.none = Option.some x) : x ∈ l i :=
    hs ((Lists.argAux_mem (r i) _ _ _ hx).resolve_left (by simp))
  have cap : PrefixBound Γ l (fun _ => Option.none) g := by
    refine ⟨_, hl.space.plus 4, ?_⟩
    intro i s hs
    cases he : s.foldl (g i) Option.none with
    | none => simp
    | some x =>
      have := size_mem (old i s hs.subset x he)
      rw [size_some]
      omega
  apply hl.foldl Fast.none g cap
  intro Δ u a x ha hx mx pos
  apply ha.optionCases
  · intro Θ v no
    exact (hx.via v).some.congr fun i => by rw [no i]; rfl
  · intro Θ v y hy yes
    have my (i : Θ.I) : y i ∈ l (u (v i)) := by
      obtain ⟨s, hs, he⟩ := pos (v i)
      exact old _ s (fun _ hm => hs.subset (List.mem_append_left _ hm)) _
        (he.symm.trans (yes i))
    have cmp := step (u.comp v) _ _ (hx.via v) hy (fun i => mx (v i)) my
    let _ : DecidablePred (fun i => r ((u.comp v) i) (x (v i)) (y i)) :=
      fun i => dr _ _ _
    apply (Fast.ite cmp (hx.via v).some hy.some).congr
    intro i
    rw [yes i]
    rfl

theorem argminBy {B : Γ.I → Type} [∀ i, Preorder (B i)] [∀ i, DecidableLT (B i)]
    (hl : Fast Γ l) (f : ∀ i, A i → B i)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x y : ∀ i, A (u i)),
      Fast Δ x → Fast Δ y → (∀ i, x i ∈ l (u i)) → (∀ i, y i ∈ l (u i)) →
      Fast Δ (fun i => decide (f (u i) (x i) < f (u i) (y i)))) :
    Fast Γ (fun i => (l i).argmin (f i)) :=
  hl.argBy (fun i x y => f i x < f i y) step

theorem argmaxBy {B : Γ.I → Type} [∀ i, Preorder (B i)] [∀ i, DecidableLT (B i)]
    (hl : Fast Γ l) (f : ∀ i, A i → B i)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x y : ∀ i, A (u i)),
      Fast Δ x → Fast Δ y → (∀ i, x i ∈ l (u i)) → (∀ i, y i ∈ l (u i)) →
      Fast Δ (fun i => decide (f (u i) (x i) < f (u i) (y i)))) :
    Fast Γ (fun i => (l i).argmax (f i)) :=
  hl.argBy (fun i x y => f i y < f i x)
    (fun u x y hx hy mx my => step u y x hy hx my mx)

theorem argmin (hl : Fast Γ l) (f : ∀ i, A i → ℚ)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).argmin (f i)) :=
  hl.argminBy f (fun u x y hx hy mx my => (step u x hx mx).qlt (step u y hy my))

theorem argmax (hl : Fast Γ l) (f : ∀ i, A i → ℚ)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).argmax (f i)) :=
  hl.argmaxBy f (fun u x y hx hy mx my => (step u x hx mx).qlt (step u y hy my))

theorem argminNat (hl : Fast Γ l) (f : ∀ i, A i → ℕ)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).argmin (f i)) :=
  hl.argminBy f (fun u x y hx hy mx my => (step u x hx mx).nlt (step u y hy my))

theorem argmaxNat (hl : Fast Γ l) (f : ∀ i, A i → ℕ)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (l i).argmax (f i)) :=
  hl.argmaxBy f (fun u x y hx hy mx my => (step u x hx mx).nlt (step u y hy my))

theorem choose {seed : ∀ i, A i} (hl : Fast Γ l) (hs : Fast Γ seed) (f : ∀ i, A i → ℚ)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ seed (u i) :: l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => Best.choose (f i) (seed i) (l i)) := by
  let g := fun (i : Γ.I) (a x : A i) => if f i x < f i a then x else a
  have live (i : Γ.I) (s : List (A i)) (h : s ⊆ l i) :
      s.foldl (g i) (seed i) ∈ seed i :: l i := by
    rw [show s.foldl (g i) (seed i) = Best.choose (f i) (seed i) s from Lists.seeded _ _ _]
    exact List.mem_cons.mpr ((Best.choose_spec _ _ _).1.imp_right (fun hx => h hx))
  have cap : PrefixBound Γ l seed g := by
    refine ⟨_, (hs.cons hl).space, ?_⟩
    exact fun i s h => size_mem (live i s h.subset)
  apply (hl.foldl hs g cap ?_).congr (fun _ => Lists.seeded _ _ _)
  intro Δ u a x ha hx mx pos
  have ma (i : Δ.I) : a i ∈ seed (u i) :: l (u i) := by
    obtain ⟨s, hm, he⟩ := pos i
    rw [he]
    exact live _ _ (fun _ hy => hm.subset (List.mem_append_left _ hy))
  have score := step u x hx (fun i => List.mem_cons_of_mem _ (mx i))
  exact Fast.ite (score.qlt (step u a ha ma)) hx ha

end Fast
end KSum.BT

/-!
# Finite sets have a canonical tape

The sorted list uses the lexicographic order of the fully encoded
element words. No enumeration of the ambient type is used. In particular
the arbitrary ordering of Finset.toList is not observed by a program.
-/

namespace KSum.BT

section
variable {A : Type} [Enc A]

def tapeLE (x y : A) : Prop := (put x).tape ≤ (put y).tape

instance : DecidableRel (tapeLE (A := A)) :=
  fun x y => inferInstanceAs (Decidable ((put x).tape ≤ (put y).tape))

instance : IsTrans A tapeLE where
  trans _ _ _ h k := le_trans (show _ ≤ _ from h) (show _ ≤ _ from k)

instance : Std.Total (tapeLE (A := A)) where
  total x y := le_total (put x).tape (put y).tape

instance : Std.Antisymm (tapeLE (A := A)) where
  antisymm _ _ h k := Enc.inj (D.tape_injective (le_antisymm h k))

def tapeCmp (x y : A) : Bool := decide (tapeLE x y)

theorem tapeCmp_trans (x y z : A) (h : tapeCmp x y = true) (k : tapeCmp y z = true) :
    tapeCmp x z = true := decide_eq_true
  (le_trans (show (put x).tape ≤ (put y).tape from of_decide_eq_true h)
    (show (put y).tape ≤ (put z).tape from of_decide_eq_true k))

theorem tapeCmp_total (x y : A) : (tapeCmp x y || tapeCmp y x) = true := by
  simp only [tapeCmp, Bool.or_eq_true, decide_eq_true_eq]
  exact le_total _ _

def canonical (s : Finset A) := s.sort tapeLE

@[simp] theorem mem_canonical {x : A} {s : Finset A} : x ∈ canonical s ↔ x ∈ s :=
  Finset.mem_sort tapeLE

@[simp] theorem length_canonical (s : Finset A) : (canonical s).length = s.card :=
  Finset.length_sort tapeLE

theorem nodup_canonical (s : Finset A) : (canonical s).Nodup :=
  Finset.sort_nodup s tapeLE

@[simp] theorem canonical_toFinset [DecidableEq A] (s : Finset A) :
    (canonical s).toFinset = s := Finset.sort_toFinset _ _

theorem canonical_injective : Function.Injective (canonical (A := A)) := by
  intro s t e
  ext x
  rw [← mem_canonical, e, mem_canonical]

instance : Enc (Finset A) where
  put s := put (canonical s)
  inj := fun _ _ h => canonical_injective (Enc.inj h)

/-- Sorting a deduplicated sequence gives the unique representative of
its finite set. This equality supplies the actual encoding algorithm. -/
theorem canonical_build [DecidableEq A] (l : List A) :
    canonical l.toFinset = l.dedup.mergeSort tapeCmp := by
  let t := l.dedup.mergeSort tapeCmp
  have nd : t.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr l.nodup_dedup
  have eq : t.toFinset = l.toFinset := by
    ext x
    simp only [t, List.mem_toFinset, List.mem_mergeSort, List.mem_dedup]
  have sorted : t.Pairwise tapeLE := by
    have pw := List.pairwise_mergeSort tapeCmp_trans tapeCmp_total l.dedup
    simpa only [tapeCmp, decide_eq_true_eq] using pw
  rw [← eq]
  exact (List.toFinset_sort tapeLE nd).mpr sorted

theorem sum_canonical {B : Type} [AddCommMonoid B] (s : Finset A) (f : A → B) :
    ((canonical s).map f).sum = ∑ x ∈ s, f x := by
  classical
  rw [← List.sum_toFinset f (nodup_canonical s), canonical_toFinset]

theorem size_finset (s : Finset A) : size s = 2 + ∑ a ∈ s, (2 + size a) := by
  change size (canonical s) = _
  rw [size_list_eq, sum_canonical]

theorem size_subset {s t : Finset A} (h : s ⊆ t) : size s ≤ size t := by
  rw [size_finset, size_finset t]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg h
    (fun _ _ _ => Nat.zero_le _)) _

theorem size_toFinset [DecidableEq A] (l : List A) : size l.toFinset ≤ size l := by
  change size (canonical l.toFinset) ≤ _
  rw [canonical_build, size_perm (List.mergeSort_perm _ _)]
  exact size_sublist l.dedup_sublist

theorem size_set_mem {x : A} {s : Finset A} (hx : x ∈ s) : size x ≤ size s :=
  size_mem (mem_canonical.mpr hx)

theorem size_card (s : Finset A) : s.card ≤ size s :=
  (length_canonical s).symm.le.trans (size_length (canonical s))

theorem size_finset_le (s : Finset A) (n : ℕ) (h : ∀ x ∈ s, size x ≤ n) :
    size s ≤ s.card * (2+n) + 2 := by
  rw [← length_canonical]
  exact size_list _ _ (fun x hx => h x (mem_canonical.mp hx))

end

namespace Fast
variable {Γ : Scope} {A : Γ.I → Type} [∀ i, Enc (A i)] {l : ∀ i, List (A i)}
    {s : ∀ i, Finset (A i)} {x y : ∀ i, A i}

theorem lex (hx : Fast Γ x) (hy : Fast Γ y) :
    Fast Γ (fun i => tapeCmp (x i) (y i)) := by
  apply (hx.pair hy).apply_op .lex
  intro i
  rfl

theorem toFinset [∀ i, DecidableEq (A i)] (hl : Fast Γ l) :
    Fast Γ (fun i => (l i).toFinset) := by
  have s := hl.dedup.mergeSort (fun _ => tapeCmp)
    (fun _ _ _ hx hy _ _ => hx.lex hy)
    (fun _ x _ y _ z _ => tapeCmp_trans x y z)
    (fun _ x _ y _ => tapeCmp_total x y)
  apply s.of_put
  intro i
  exact congrArg put (canonical_build (l i)).symm

theorem setList (hs : Fast Γ s) : Fast Γ (fun i => canonical (s i)) :=
  hs.of_put (fun _ => rfl)

theorem card (hs : Fast Γ s) : Fast Γ (fun i => (s i).card) :=
  hs.setList.length.congr (fun _ => length_canonical _)

theorem cardBound (hs : Fast Γ s) : Small Γ (fun i => (s i).card) :=
  hs.space.mono (fun _ => size_card _)

theorem setMem [∀ i, DecidableEq (A i)] (hs : Fast Γ s) (hx : Fast Γ x) :
    Fast Γ (fun i => decide (x i ∈ s i)) :=
  (hs.setList.mem hx).congr (fun _ => by simp)

theorem nonempty (hs : Fast Γ s) : Fast Γ (fun i => decide (s i).Nonempty) :=
  ((Fast.const (0 : ℕ)).nlt hs.card).congr (fun i =>
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Finset.card_pos]))

end Fast
end KSum.BT

namespace KSum.BT

section
variable {A B : Type} [Enc A] [Enc B] [Fintype A]

/-- Full finite lookup, represented with a key column. The chosen order
is fixed by the contents, even on a domain with no input ordering. -/
def entries (f : A → B) := (canonical (Finset.univ : Finset A)).map (fun a => (a, f a))

omit [Enc B] in
theorem mem_entries {f : A → B} {a : A} {b : B} : (a,b) ∈ entries f ↔ f a = b := by
  simp [entries]

instance : Enc (A → B) where
  put f := put (entries f)
  inj := by
    intro f g e
    have h := Enc.inj e
    funext x
    exact (mem_entries.mp (h ▸ (mem_entries.mpr (rfl : f x = f x)) : (x,f x) ∈ entries g)).symm

theorem size_univ (x : A) : size x ≤ size (Finset.univ : Finset A) :=
  size_set_mem (Finset.mem_univ _)

theorem size_function (f : A → B) (m : ℕ) (h : ∀ a, size (f a) ≤ m) :
    size f ≤ size (Finset.univ : Finset A) * (2+(2+size (Finset.univ : Finset A)+m)) + 2 := by
  change size (entries f) ≤ _
  refine (size_list _ (2+size (Finset.univ : Finset A)+m) (fun p hp => ?_)).trans ?_
  · obtain ⟨a,b⟩ := p
    rw [← mem_entries.mp hp,size_pair]
    exact Nat.add_le_add (Nat.add_le_add_left (size_univ a) _) (h _)
  · rw [entries,List.length_map,length_canonical]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (size_card _)) _

omit [Enc B] in
theorem lookup_entries [DecidableEq A] (f : A → B) (x : A) :
    (entries f).find? (fun p => decide (p.1=x)) = some (x, f x) := by
  have go (l : List A) (hx : x ∈ l) :
      (l.map (fun a => (a, f a))).find? (fun p => decide (p.1=x)) = some (x, f x) := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      rw [List.map_cons,List.find?_cons]
      by_cases h : a=x
      · simp [h]
      · simp only [h]
        exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))
  exact go _ (mem_canonical.mpr (Finset.mem_univ _))

end

namespace Fast
variable {Γ : Scope} {A B : Γ.I → Type}
    [∀ i, Enc (A i)] [∀ i, Enc (B i)] [∀ i, Fintype (A i)]

theorem domain [∀ i, DecidableEq (A i)] {xs : ∀ i, List (A i)}
    (h : Fast Γ xs) (e : ∀ i x, x ∈ xs i) :
    Fast Γ (fun i => (Finset.univ : Finset (A i))) :=
  h.toFinset.congr fun i => Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (e i x)

theorem domProd [∀ i, Fintype (B i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    (ha : Fast Γ (fun i => (Finset.univ : Finset (A i))))
    (hb : Fast Γ (fun i => (Finset.univ : Finset (B i)))) :
    Fast Γ (fun i => (Finset.univ : Finset (A i × B i))) :=
  (ha.setList.product hb.setList).domain fun _ _ => List.mem_product.mpr ⟨mem_canonical.mpr (Finset.mem_univ _),mem_canonical.mpr (Finset.mem_univ _)⟩

theorem domOpt [∀ i, DecidableEq (A i)] (ha : Fast Γ (fun i => (Finset.univ : Finset (A i)))) :
    Fast Γ (fun i => (Finset.univ : Finset (Option (A i)))) := by
  have h := ha.setList.map (fun _ => Option.some) (fun _ _ ha _ => ha.some)
  exact (Fast.none.cons h).domain fun _ x => by cases x <;> simp

theorem domFin {n : Γ.I → ℕ} (h : Fast Γ n) (s : Small Γ n) :
    Fast Γ (fun i => (Finset.univ : Finset (Fin (n i)))) :=
  (h.finRange s).domain fun _ x => List.mem_finRange x

theorem tabulate (dom : Fast Γ (fun i => (Finset.univ : Finset (A i))))
    (f : ∀ i, A i → B i)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (a : ∀ i, A (u i)), Fast Δ a →
      Fast Δ (fun i => f (u i) (a i))) : Fast Γ f :=
  (dom.setList.map (fun i a => (a,f i a))
    (fun u a ha _ => ha.pair (step u a ha))).of_put fun _ => rfl

theorem lookup [∀ i, DecidableEq (A i)] {f : ∀ i, A i → B i}
    (hf : Fast Γ f) {x : ∀ i, A i} (hx : Fast Γ x) :
    Fast Γ (fun i => f i (x i)) := by
  have h : Fast Γ (fun i => entries (f i)) := hf.of_put fun _ => rfl
  have he := (h.find? (fun i p => decide (p.1 = x i))
    fun u _ hp _ => hp.fst.eq (hx.via u)).congr (fun i => lookup_entries (f i) (x i))
  exact (he.get (fun _ => rfl)).snd

end Fast
end KSum.BT

/-! Operations on finite supports. All tests and transformations use
canonical lists and recanonicalize their output when needed. -/

namespace KSum.BT
section Width

variable {A B : Type} [Enc A] [Enc B]

theorem size_union [DecidableEq A] (s t : Finset A) :
    size (s ∪ t) + 2 ≤ size s + size t := by
  have eq := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun x => 2 + size x)
  rw [size_finset, size_finset s, size_finset t]
  omega

omit [Enc A] in
theorem size_biUnion [DecidableEq B] (s : Finset A) (f : A → Finset B) :
    size (s.biUnion f) ≤ 2 + ∑ x ∈ s, size (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size_finset]
  | @insert x s hx ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hx]
    have h := size_union (f x) (s.biUnion f)
    omega

theorem size_insert [DecidableEq A] (s : Finset A) (a : A) :
    size (insert a s) ≤ 2 + size a + size s := by
  have h := size_toFinset (a :: canonical s)
  rw [List.toFinset_cons, canonical_toFinset, size_cons] at h
  exact h

end Width

namespace Fast

variable {Γ : Scope} {A B : Γ.I → Type} [∀ i, Enc (A i)] [∀ i, Enc (B i)]
    {s t : ∀ i, Finset (A i)} {x : ∀ i, A i}

theorem emptySet : Fast Γ (fun i => (∅ : Finset (A i))) := by
  apply (Fast.nil (A := A)).of_put
  intro i
  change put ([] : List (A i)) = put (canonical (∅ : Finset (A i)))
  exact congrArg put (List.eq_nil_of_length_eq_zero (by simp)).symm

theorem image [∀ i, DecidableEq (B i)] (hs : Fast Γ s) (f : ∀ i, A i → B i)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ s (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (s i).image (f i)) := by
  apply (hs.setList.map f
    (fun u y hy mem => step u y hy (fun i => mem_canonical.mp (mem i)))).toFinset.congr
  intro i
  ext y
  simp only [List.mem_toFinset, List.mem_map, mem_canonical, Finset.mem_image]

theorem biUnion [∀ i, DecidableEq (B i)] (hs : Fast Γ s) (f : ∀ i, A i → Finset (B i))
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ s (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => (s i).biUnion (f i)) := by
  apply (hs.setList.flatMap (fun i y => canonical (f i y))
    (fun u y hy mem => (step u y hy (fun i => mem_canonical.mp (mem i))).setList)).toFinset.congr
  intro i
  ext y
  simp only [List.mem_toFinset, List.mem_flatMap, mem_canonical, Finset.mem_biUnion]

theorem setCount (hs : Fast Γ s) (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)]
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ s (u i)) → Fast Δ (fun i => decide (p (u i) (x i)))) :
    Fast Γ (fun i => ((s i).filter (p i)).card) := by
  apply (hs.setList.filter (fun i x => decide (p i x))
    (fun u y hy mem => step u y hy (fun i => mem_canonical.mp (mem i)))).length.congr
  intro i
  classical
  have eq : ((canonical (s i)).filter (fun x => decide (p i x))).toFinset =
      (s i).filter (p i) := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, mem_canonical, Finset.mem_filter, decide_eq_true_eq]
  rw [← eq]
  exact (List.toFinset_card_of_nodup ((nodup_canonical (s i)).filter _)).symm

variable [∀ i, DecidableEq (A i)]

theorem setFilter (hs : Fast Γ s) (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)]
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ s (u i)) → Fast Δ (fun i => decide (p (u i) (x i)))) :
    Fast Γ (fun i => (s i).filter (p i)) := by
  apply (hs.setList.filter (fun i x => decide (p i x))
    (fun u y hy mem => step u y hy (fun i => mem_canonical.mp (mem i)))).toFinset.congr
  intro i
  ext y
  simp only [List.mem_toFinset, List.mem_filter, mem_canonical, Finset.mem_filter, decide_eq_true_eq]

theorem setSingleton (hx : Fast Γ x) : Fast Γ (fun i => ({x i} : Finset (A i))) :=
  hx.singleton.toFinset.congr (fun _ => by simp)

theorem insert (hs : Fast Γ s) (hx : Fast Γ x) :
    Fast Γ (fun i => Insert.insert (x i) (s i)) :=
  (hx.cons hs.setList).toFinset.congr (fun _ => by simp)

theorem union (hs : Fast Γ s) (ht : Fast Γ t) :
    Fast Γ (fun i => s i ∪ t i) :=
  (hs.setList.append ht.setList).toFinset.congr (fun _ => by simp)

theorem inter (hs : Fast Γ s) (ht : Fast Γ t) :
    Fast Γ (fun i => s i ∩ t i) :=
  (hs.setFilter (fun i a => a ∈ t i) (fun u _ hx _ => (ht.via u).setMem hx)).congr
    (fun _ => Finset.filter_mem_eq_inter)

theorem erase (hs : Fast Γ s) (hx : Fast Γ x) :
    Fast Γ (fun i => (s i).erase (x i)) := by
  apply (hs.setFilter (fun i a => ¬ a = x i)
    (fun u _ hy _ => (hy.eq (hx.via u)).decideNot)).congr
  intro i
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, and_comm]

theorem sdiff (hs : Fast Γ s) (ht : Fast Γ t) :
    Fast Γ (fun i => s i \ t i) := by
  apply (hs.setFilter (fun i a => a ∉ t i)
    (fun u _ hx _ => ((ht.via u).setMem hx).decideNot)).congr
  intro i
  ext y
  exact Finset.mem_filter.trans Finset.mem_sdiff.symm

theorem subset (hs : Fast Γ s) (ht : Fast Γ t) :
    Fast Γ (fun i => decide (s i ⊆ t i)) := by
  apply (hs.setList.all (fun i x => decide (x ∈ t i))
    (fun u _ hx _ => (ht.via u).setMem hx)).congr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.all_eq_true, mem_canonical, Finset.subset_iff]

theorem disjoint (hs : Fast Γ s) (ht : Fast Γ t) :
    Fast Γ (fun i => decide (Disjoint (s i) (t i))) := by
  apply ((hs.inter ht).eq Fast.emptySet).congr
  intro i
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Finset.disjoint_iff_inter_eq_empty])

end Fast
end KSum.BT

/-! Measured summation over arbitrary rational lists and finite sets.
All intermediate sums, including zero and sums with cancellation, are
covered by the same bit-width argument. -/

namespace KSum.BT.Fast

variable {Γ : Scope}

theorem listSum {l : Γ.I → List ℚ} (hl : Fast Γ l) :
    Fast Γ (fun i => (l i).sum) := by
  let op := fun (_ : Γ.I) (x y : ℚ) => x + y
  have bound : SuffixBound Γ l (fun _ => (0 : ℚ)) op := by
    refine ⟨_, BitSizes.sumBound_poly hl.listLength hl.space, ?_⟩
    intro i t ht
    change size (t.foldr (· + ·) 0) ≤ _
    rw [← List.sum_eq_foldr]
    exact (BitSizes.sum_list (B := size (l i)) (fun _ h => size_mem (ht.subset h))).trans
      (BitSizes.sumBound_mono ht.length_le)
  exact (hl.foldr (Fast.const (0 : ℚ)) op bound
    (fun _ _ _ hx hr _ _ => hx.qadd hr)).congr (fun _ => List.sum_eq_foldr.symm)

variable {A : Γ.I → Type} [∀ i, Enc (A i)] {s : ∀ i, Finset (A i)}

theorem sumSpace (hs : Fast Γ s) (f : ∀ i, A i → ℚ)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ s (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    ∃ m, Small Γ m ∧ ∀ i, ∀ t ⊆ s i, size (∑ x ∈ t, f i x) ≤ m i := by
  obtain ⟨n, hn, terms⟩ := hs.setList.pointwiseSize f
    (fun u x hx hm => step u x hx (fun i => mem_canonical.mp (hm i)))
  refine ⟨_, BitSizes.sumBound_poly hs.cardBound hn, ?_⟩
  intro i t ht
  exact (BitSizes.sum_finset (B := n i)
    (fun x hx => terms i x (mem_canonical.mpr (ht hx)))).trans
      (BitSizes.sumBound_mono (Finset.card_le_card ht))

theorem sum (hs : Fast Γ s) (f : ∀ i, A i → ℚ)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ s (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => ∑ x ∈ s i, f i x) := by
  let op := fun (i : Γ.I) (x : A i) (y : ℚ) => f i x + y
  have cap : SuffixBound Γ (fun i => canonical (s i)) (fun _ => (0 : ℚ)) op := by
    classical
    obtain ⟨m, hm, space⟩ := hs.sumSpace f step
    refine ⟨m, hm, ?_⟩
    intro i l hl
    have sub : l.toFinset ⊆ s i := fun _ h =>
      mem_canonical.mp (hl.subset (List.mem_toFinset.mp h))
    have width := space i l.toFinset sub
    rw [List.sum_toFinset _ ((nodup_canonical (s i)).sublist hl.sublist),
      List.sum_eq_foldr, List.foldr_map] at width
    exact width
  apply (hs.setList.foldr (Fast.const (0 : ℚ)) op cap ?_).congr
  · intro i
    rw [← sum_canonical, List.sum_eq_foldr, List.foldr_map]
  · intro Δ u x y hx hy hm _
    exact (step u x hx (fun i => mem_canonical.mp (hm i))).qadd hy

end KSum.BT.Fast

/-!
# Sorting, selection and finite supports on the binary machine

The imported modules implement stable comparison sorting, the exact
argmin/argmax and seeded minimum, canonical finite-set encodings, and
rational summation. This file adds typical combinations used by the
graph and ledger computations.
-/

namespace KSum.BT.Fast

variable {Γ : Scope} {A B : Γ.I → Type} [∀ i, Enc (A i)] [∀ i, Enc (B i)]
    {s : ∀ i, Finset (A i)} {t : ∀ i, Finset (B i)} {l : ∀ i, List (A i)}

theorem setProduct [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    (hs : Fast Γ s) (ht : Fast Γ t) :
    Fast Γ (fun i => s i ×ˢ t i) := by
  apply (hs.setList.product ht.setList).toFinset.congr
  intro i
  ext x
  rcases x with ⟨x, y⟩
  rw [List.mem_toFinset]
  change (x,y) ∈ canonical (s i) ×ˢ canonical (t i) ↔ (x,y) ∈ s i ×ˢ t i
  simp

theorem setFilterBool [∀ i, DecidableEq (A i)] (hs : Fast Γ s) (p : ∀ i, A i → Bool)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ s (u i)) → Fast Δ (fun i => p (u i) (x i))) :
    Fast Γ (fun i => (s i).filter (fun x => p i x = true)) :=
  hs.setFilter (fun i x => p i x = true)
    (fun u x hx hm => (step u x hx hm).congr fun _ => by simp)

theorem setAll (hs : Fast Γ s) (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)]
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ s (u i)) → Fast Δ (fun i => decide (p (u i) (x i)))) :
    Fast Γ (fun i => decide (∀ x ∈ s i, p i x)) := by
  apply (hs.setList.all (fun i x => decide (p i x))
    (fun u y hy mem => step u y hy (fun i => mem_canonical.mp (mem i)))).congr
  intro i
  exact Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true, mem_canonical, decide_eq_true_eq])

theorem setAny (hs : Fast Γ s) (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)]
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ s (u i)) → Fast Δ (fun i => decide (p (u i) (x i)))) :
    Fast Γ (fun i => decide (∃ x ∈ s i, p i x)) := by
  apply (hs.setList.any (fun i x => decide (p i x))
    (fun u y hy mem => step u y hy (fun i => mem_canonical.mp (mem i)))).congr
  intro i
  exact Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true, mem_canonical, decide_eq_true_eq])

theorem sumOfList [∀ i, DecidableEq (A i)] (hl : Fast Γ l) (f : ∀ i, A i → ℚ)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => ∑ x ∈ (l i).toFinset, f i x) :=
  hl.toFinset.sum f (fun u x hx hm => step u x hx (fun i => List.mem_toFinset.mp (hm i)))

theorem sumMap (hl : Fast Γ l) (f : ∀ i, A i → ℚ)
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => f (u i) (x i))) :
    Fast Γ (fun i => ((l i).map (f i)).sum) :=
  (hl.map f step).listSum

end KSum.BT.Fast

/-! A rational harmonic number as an actual sum of computed reciprocals. -/
namespace KSum.BT.Fast

theorem harmonic {Γ : Scope} {n : Γ.I → ℕ} (hn : Fast Γ n) (sn : Small Γ n) :
    Fast Γ (fun i => Move.harmonic (n i)) := by
  let term := fun i : ℕ => 1 / ((i+1 : ℕ) : ℚ)
  have eq (k : ℕ) : ((List.range k).map term).sum = Move.harmonic k := by
    induction k with
    | zero => simp [Move.harmonic]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Move.harmonic]
      simp [term]
  exact ((hn.range sn).sumMap (fun _ => term) (fun _ _ hj _ =>
    (Fast.const (1 : ℚ)).qdiv (hj.nadd (Fast.const 1)).cast)).congr (fun i => eq (n i))

end KSum.BT.Fast
