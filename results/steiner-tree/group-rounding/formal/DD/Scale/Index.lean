import KSum.Partition
/-! Finite class accounting. All ranks count nonempty classes among the
specified terminals. No assumption of simplicity or absence of loops. -/
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E I J : Type} [DecidableEq V] [DecidableEq E]
   {T U : Finset V} {G : Network V E} {L : List E}

def bucket (T : Finset V) (f : V → V) (b : V) := T.filter fun i => f i = b
def size (T : Finset V) (f : V → V) := (T.image f).card

omit [DecidableEq E] in
theorem name_fix (G : Network V E) (L : List E) (x : V) :
    Partition.labels G L (Partition.labels G L x) = Partition.labels G L x := by
  unfold Partition.labels
  induction L generalizing x with
  | nil => rfl
  | cons e es ih =>
    simp only [Kruskal.mergers,Kruskal.label]
    by_cases h : Kruskal.label (Kruskal.mergers G es) x =
        Kruskal.label (Kruskal.mergers G es) (G.ends e).2
    · rw [ite_eq_left h,ih];split <;> rfl
    · rw [ite_eq_right h,ih,ite_eq_right h]

theorem to_name (G : Network V E) (L : List E) (x : V) :
    Reach G L.toFinset x (Partition.labels G L x) :=
  (Partition.labels_iff ..).mp (name_fix G L x).symm

omit [DecidableEq E] in
theorem inside {f : V → V} {b x : V} : x ∈ bucket T f b ↔ x ∈ T ∧ f x = b := mem_filter

omit [DecidableEq E] in
theorem bucket_ne {f : V → V} {b : V} (h : b ∈ T.image f) : (bucket T f b).Nonempty := by
  obtain ⟨i,j,e⟩ := mem_image.mp h
  exact ⟨i,inside.mpr ⟨j,e⟩⟩

omit [DecidableEq E] in
theorem bucket_sub (T : Finset V) (f : V → V) (b : V) : bucket T f b ⊆ T := filter_subset .. 

omit [DecidableEq E] in
theorem inside_eq {f : V → V} {b x : V} (m : x ∈ bucket T f b) (y : V) (k : y ∈ T) :
    y ∈ bucket T f b ↔ f y = f x := by rw [(inside.mp m).2,inside,and_iff_right k]

omit [DecidableEq E] in
theorem mass (T : Finset V) (f g : V → V)
    (h : ∀ x ∈ T, ∀ y ∈ T, f x = f y → g x = g y) :
    ∑ b ∈ T.image g, size (bucket T g b) f = size T f := by
  let c := fun b => (bucket T g b).image f
  have all : (T.image g).biUnion c = T.image f := by
    ext y
    rw [mem_biUnion,mem_image]
    constructor
    · rintro ⟨b,_,e⟩
      obtain ⟨x,m,rfl⟩ := mem_image.mp e
      exact ⟨x,(inside.mp m).1,rfl⟩
    · rintro ⟨x,m,rfl⟩
      exact ⟨g x,mem_image_of_mem _ m,mem_image_of_mem _ (inside.mpr ⟨m,rfl⟩)⟩
  have uniq : (T.image g : Set V).PairwiseDisjoint c := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro v l r
    obtain ⟨x,m,d⟩ := mem_image.mp l
    obtain ⟨y,n,e⟩ := mem_image.mp r
    have p := inside.mp m
    have q := inside.mp n
    exact ne (p.2.symm.trans ((h _ p.1 _ q.1 (d.trans e.symm)).trans q.2))
  exact (card_biUnion uniq).symm.trans (congrArg Finset.card all)

omit [DecidableEq E] in
theorem representatives (T : Finset V) (f : V → V) :
    ∃ R : Finset V, R ⊆ T ∧ R.card = size T f ∧
      ∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | nz
  · exact ⟨∅,by simp [size]⟩
  have : Nonempty V := ⟨nz.choose⟩
  have e (b : V) : b ∈ T.image f → ∃ x ∈ T, f x = b := mem_image.mp
  choose! g a b using e
  refine ⟨(T.image f).image g,?_,?_,?_⟩
  · exact image_subset_iff.mpr a
  · exact card_image_of_injOn (fun i hi j hj eq =>
      (b i hi).symm.trans ((congrArg f eq).trans (b j hj)))
  · intro x hx y hy eq
    obtain ⟨i,p,rfl⟩ := mem_image.mp hx
    obtain ⟨j,q,rfl⟩ := mem_image.mp hy
    rw [b i p,b j q] at eq
    rw [eq]

omit [DecidableEq E] in
theorem coarser {f g : V → V} (h : ∀ x ∈ T, ∀ y ∈ T, f x = f y → g x = g y) :
    size T g ≤ size T f := by
  obtain ⟨R,v,t,m⟩ := representatives T g
  have inj : Set.InjOn f (R:Set V) :=
    fun x u y w e => m _ u _ w (h _ (v u) _ (v w) e)
  exact t.ge.trans ((card_image_of_injOn inj).ge.trans
    (card_le_card (image_mono f v)))

omit [DecidableEq E] in
theorem shrinks {f g : V → V} (h : ∀ x ∈ T, ∀ y ∈ T, f x = f y → g x = g y)
    {a b : V} (x : a ∈ T) (y : b ∈ T) (m : f a ≠ f b) (n : g a = g b) :
    size T g < size T f := by
  obtain ⟨R,v,t,i⟩ := representatives T g
  have inj : Set.InjOn f (R:Set V) :=
    fun x u y w e => i _ u _ w (h _ (v u) _ (v w) e)
  have sub : R.image f ⊂ T.image f := by
    refine ⟨image_mono f v,?_⟩
    intro p
    obtain ⟨z,r,k⟩ := mem_image.mp (p (mem_image_of_mem f x))
    obtain ⟨w,l,d⟩ := mem_image.mp (p (mem_image_of_mem f y))
    have eq := i _ r _ l ((h _ (v r) _ x k).trans (n.trans (h _ y _ (v l) d.symm)))
    exact m (k.symm.trans ((congrArg f eq).trans d))
  exact t.ge.trans_lt ((card_image_of_injOn inj).ge.trans_lt (card_lt_card sub))

end
end DD.Scale
