import Word3.OrbitInterface

/-!
The bit count is a count of compatible row/source records. The first
observation is made before relabelling, the second after relabelling.
Reindexing the first one uses exactly the same binary displacement as the
orbit address. Independent inverse choices can only decrease this count.
-/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped Classical

theorem shift_mem (r i : Slot) (a : Finset Slot) : i ∈ shift r a ↔ r+i ∈ a := by
  rw [shift,mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rwa [←add_assoc,slot_self,zero_add]
  · intro h
    exact ⟨_,h,by rw [←add_assoc,slot_self,zero_add]⟩

variable {G : Type*} [Fintype G] [DecidableEq G] {k : ℕ}

def oldView (s : Layout G k) (r : G → Slot) (w : Word G) : ↥((moved s r)ᶜ) → Bool :=
  fun gi => w gi.val.1 (r gi.val.1 + gi.val.2)

def newView (t : Layout G k) (w : Word G) : ↥(source t) → Bool :=
  fun gi => w gi.val.1 gi.val.2

theorem oldView_eq (s : Layout G k) (r : G → Slot) (w v : Word G) :
    oldView s r w = oldView s r v ↔ side false s w = side false s v := by
  constructor
  · intro h
    funext g i
    by_cases hi : i ∈ cells (s.val g)
    · simp [side,clip,sideMask,hi]
    · have hm : (g,r g+i) ∈ (moved s r)ᶜ := by
        simp [moved,positions,shift_mem,←add_assoc,slot_self,hi]
      have he := congrFun h ⟨(g,r g+i),hm⟩
      simpa [oldView,side,clip,sideMask,hi,←add_assoc,slot_self] using he
  · intro h
    funext gi
    rcases gi with ⟨⟨g,i⟩,hi⟩
    have hm : r g + i ∉ cells (s.val g) := by simpa [moved,positions,shift_mem] using hi
    have he := congrFun (congrFun h g) (r g+i)
    simpa [oldView,side,clip,sideMask,hm] using he

omit [DecidableEq G] in
theorem newView_eq (t : Layout G k) (w v : Word G) :
    newView t w = newView t v ↔ side true t w = side true t v := by
  constructor
  · intro h
    funext g i
    by_cases hi : i ∈ cells (t.val g)
    · have hm : (g,i) ∈ source t := by simp [source,positions,hi]
      have he := congrFun h ⟨(g,i),hm⟩
      simpa [newView,side,clip,sideMask,hi] using he
    · simp [side,clip,sideMask,hi]
  · intro h
    funext gi
    rcases gi with ⟨⟨g,i⟩,hi⟩
    have hm : i ∈ cells (t.val g) := by simpa [source,positions] using hi
    have he := congrFun (congrFun h g) i
    simpa [newView,side,clip,sideMask,hm] using he

theorem actual_views (s t : Layout G k) (r : G → Slot) (w : Word G) :
    (observe (moved s r) (source t) (Function.uncurry (translate r w))).val =
      (oldView s r w,newView t (translate r w)) := rfl

variable {H A B : Type*} [DecidableEq H] [DecidableEq A] [DecidableEq B]
  (p : ℕ) [Fact p.Prime] [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
  [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) B]
  (P : G → H) (R : G × Slot → A) (U : G × Slot → B)

def views (s t : Layout G k) (r : G → Slot) (x : Values H A B) :=
  (oldView s r (Function.invFun (encode p P R false s) x.1),
    newView t (Function.invFun (encode p P U true t) x.2))

def compatible (s t : Layout G k) (r : G → Slot) : Finset (Values H A B) :=
  (sideImage p P R false s ×ˢ sideImage p P U true t).filter fun x =>
    Agree (moved s r) (source t) (views p P R U s t r x).1 (views p P R U s t r x).2

private theorem inverse_side (src : Bool) (s : Layout G k) (x : H × A)
    (hx : x ∈ sideImage p P R src s) :
    hashWord p P R (side src s (Function.invFun (encode p P R src s) x)) = x := by
  obtain ⟨w,_,hw⟩ := mem_image.mp hx
  exact Function.invFun_eq (f:=encode p P R src s) ⟨w,hw⟩

theorem compatible_numeric (s t : Layout G k) (r : G → Slot) :
    (compatible p P R U s t r).card ≤ 2 ^ (4 * Fintype.card G - J s t r) := by
  let f : ↥(compatible p P R U s t r) → Pair (moved s r) (source t) :=
    fun x => ⟨views p P R U s t r x.val,(mem_filter.mp x.property).2⟩
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp x.property).1
    obtain ⟨hx',hy'⟩ := mem_product.mp (mem_filter.mp y.property).1
    have hv := congrArg Subtype.val he
    have h1 := (oldView_eq s r _ _).mp (congrArg Prod.fst hv)
    have h2 := (newView_eq t _ _).mp (congrArg Prod.snd hv)
    exact Subtype.ext (Prod.ext
      ((inverse_side p P R false s _ hx).symm.trans ((congrArg (hashWord p P R) h1).trans
        (inverse_side p P R false s _ hx')))
      ((inverse_side p P U true t _ hy).symm.trans ((congrArg (hashWord p P U) h2).trans
        (inverse_side p P U true t _ hy'))))
  rw [←compatible_count s t r,←Fintype.card_coe]
  exact Fintype.card_le_of_injective _ hi

def picked (src : Bool) (s : Layout G k) (w : Word G) : Prop :=
  side src s (Function.invFun (encode p P R src s) (encode p P R src s w)) = side src s w

omit [DecidableEq A] [DecidableEq B] in
theorem valid_picks (s : Layout G k) (C : Code G k) (cap : ℕ) (w : Word G)
    (h : valid p P R U C cap s w) :
    picked p P R false s w ∧ picked p P U true s w := by
  have h1 := congrArg (side false s) h.1
  have h2 := congrArg (side true s) h.1
  rw [selected,pack_side_row] at h1
  rw [selected,pack_side_source] at h2
  exact ⟨h1,h2⟩

theorem actual_match (s t : Layout G k) (r : G → Slot) (w v : Word G)
    (h1 : picked p P R false s w) (h2 : picked p P U true t v)
    (h : v = translate r w) :
    let x := (encode p P R false s w,encode p P U true t v)
    x ∈ compatible p P R U s t r ∧
    views p P R U s t r x = (observe (moved s r) (source t) (Function.uncurry v)).val := by
  intro x
  have he : views p P R U s t r x =
      (observe (moved s r) (source t) (Function.uncurry v)).val := by
    rw [h,actual_views]
    subst v
    exact Prod.ext ((oldView_eq s r _ _).mpr h1) ((newView_eq t _ _).mpr h2)
  refine ⟨mem_filter.mpr ⟨?_,?_⟩,he⟩
  · exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ w),mem_image_of_mem _ (mem_univ v)⟩
  · rw [he]
    exact (observe _ _ _).property

end Word3.Orbit
