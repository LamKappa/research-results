import Word3.OrbitViews

/-!
All physical completions are indexed by the bits not given by either
observation. Their effect on a new row is a fixed linear image, even
before testing admissibility. Each actual contribution uses exactly one
free string.
-/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped Classical

variable {G : Type*} [Fintype G] [DecidableEq G] {k : ℕ}
variable (s t : Layout G k) (r : G → Slot)

abbrev Given := Pair (moved s r) (source t)
abbrev Remainder := ↥(moved s r \ source t) → Bool

def completeWord (ab : Given s t r) (u : Remainder s t r) : Word G :=
  Function.curry ((splitEquiv (moved s r) (source t)).symm (ab,u))

def looseWord (u : Remainder s t r) : Word G :=
  fun g i => if h : (g,i) ∈ moved s r \ source t then u ⟨_,h⟩ else false

theorem remainder_count : Fintype.card (Remainder s t r) = 2 ^ J s t r := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    missing_card ((moved_count s r).trans (source_count t).symm),crossing_eq]

theorem unique_completion (ab : Given s t r) (w : Word G)
    (h : observe (moved s r) (source t) (Function.uncurry w) = ab) :
    ∃! u, completeWord s t r ab u = w := by
  let e := splitEquiv (moved s r) (source t)
  let x := Function.uncurry w
  have he : e x = (ab,(e x).2) := Prod.ext h rfl
  refine ⟨(e x).2, ?_, ?_⟩
  · change Function.curry (e.symm (ab,(e x).2)) = w
    rw [←he,e.symm_apply_apply]
    rfl
  · intro u hu
    have hu' : e.symm (ab,u) = x := by
      simpa only [completeWord,Function.uncurry_curry] using congrArg Function.uncurry hu
    exact congrArg Prod.snd (e.symm_apply_eq.mp hu')

variable {H A B : Type*} (p : ℕ) [Fact p.Prime]
variable [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
  [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) B]
  (P : G → H) (R : G × Slot → A) (U : G × Slot → B)

theorem split_vector (ab : Given s t r) (u : Remainder s t r) :
    vector p (side false t (completeWord s t r ab u)) =
      vector p (side false t (completeWord s t r ab (fun _ => false))) +
        vector p (looseWord s t r u) := by
  funext gi
  rcases gi with ⟨g,i⟩
  by_cases hm : (g,i) ∈ moved s r
  · by_cases ht : (g,i) ∈ source t
    · have hi : i ∈ cells (t.val g) := by simpa [source,positions] using ht
      simp [vector,side,clip,sideMask,looseWord,ht,hi]
    · have hi : i ∉ cells (t.val g) := by simpa [source,positions] using ht
      have he (f : Remainder s t r) : completeWord s t r ab f g i =
          f ⟨(g,i),mem_sdiff.mpr ⟨hm,ht⟩⟩ :=
        merge_free _ _ ab.1.1 ab.1.2 f ⟨(g,i),mem_sdiff.mpr ⟨hm,ht⟩⟩
      simp [vector,side,clip,sideMask,looseWord,hm,ht,hi,he]
  · have he (f : Remainder s t r) :
        completeWord s t r ab f g i = ab.1.1 ⟨(g,i),mem_compl.mpr hm⟩ := by
      change merge (moved s r) (source t) ab.1.1 ab.1.2 f (g,i) = _
      rw [merge,dite_eq_left hm]
    simp [vector,side,clip,looseWord,hm,he]

theorem linear_completion (ab : Given s t r) (u : Remainder s t r) :
    encode p P R false t (completeWord s t r ab u) =
      encode p P R false t (completeWord s t r ab (fun _ => false)) +
      maps p P R (vector p (looseWord s t r u)) := by
  rw [encode,hash_linear,split_vector,map_add,encode,hash_linear]

variable [DecidableEq H] [DecidableEq A] [DecidableEq B]

def joined (x : Values H A B) (hx : x ∈ compatible p P R U s t r) : Given s t r :=
  ⟨views p P R U s t r x,(mem_filter.mp hx).2⟩

theorem shifted_match (C : Code G k) (cap : ℕ) (y : ShiftBits k) (w v : Word G)
    (hw : valid p P R U C cap s w) (hv : valid p P R U C cap t v)
    (hr : rep C v = rep C w) (hn : number C v = number C w + y) :
    let r' := matrix C y
    let x := (encode p P R false s w,encode p P U true t v)
    ∃ hx : x ∈ compatible p P R U s t r',
      ∃! u, completeWord s t r' (joined s t r' p P R U x hx) u = v := by
  intro r' x
  have he : v = translate r' w := address_shift y hr hn
  obtain ⟨hx,hview⟩ := actual_match p P R U s t r' w v (valid_picks p P R U s C cap w hw).1
    (valid_picks p P R U t C cap v hv).2 he
  exact ⟨hx,unique_completion s t r' _ v (Subtype.ext hview.symm)⟩

end Word3.Orbit
