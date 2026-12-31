import BOne.Orbit
import Word3.OrbitBits

/-! Generic tagged bit layouts. The observation is indexed in OLD bit
coordinates: a bit lies in the new source when its image lies in that
source. No injectivity of a decoded integer is assumed. -/
noncomputable section
set_option autoImplicit false
namespace BOne
open Finset
open scoped Classical

structure Layout (T I G : Type) [AddCommGroup T] [AddCommGroup G] where
  mask : T → Finset I
  constant : ∀ a b, (mask a).card = (mask b).card
  shift : G →+ T
  turn : G → Equiv.Perm I
  idle : ∀ x, turn 0 x = x
  comp : ∀ d e x, turn (d+e) x = turn d (turn e x)

namespace Layout
open Word3.Orbit
variable {T I G : Type} [AddCommGroup T] [AddCommGroup G] (L : Layout T I G)
abbrev Word (T I : Type) := T × (I → Bool)

def move (d : G) (w : Word T I) : Word T I :=
  (L.shift d+w.1,w.2 ∘ (L.turn d).symm)

theorem no_move (w : Word T I) : L.move 0 w = w := by
  have h : L.turn 0 = Equiv.refl I := Equiv.ext L.idle
  simp [move,h]

theorem move_add (d e : G) (w : Word T I) :
    L.move (d+e) w = L.move d (L.move e w) := by
  have h : L.turn (d+e) = (L.turn e).trans (L.turn d) := Equiv.ext (L.comp _ _)
  simp [move,h,add_assoc,Function.comp_def]

abbrev action : AddAction G (Word T I) where
  vadd := L.move
  zero_vadd := L.no_move
  add_vadd := L.move_add

def next (d : G) (t : T) := (L.mask (L.shift d+t)).map (L.turn d).symm.toEmbedding

theorem next_mem (d : G) (t : T) (x : I) :
    x ∈ L.next d t ↔ L.turn d x ∈ L.mask (L.shift d+t) := by
  simp [next]

theorem equal_size (d : G) (t : T) :
    (L.mask t).card = (L.next d t).card := by rw [next,card_map,L.constant t (L.shift d+t)]

variable [DecidableEq I] [Fintype I]
abbrev View (d : G) (t : T) := Pair (L.mask t) (L.next d t)
abbrev Free (d : G) (t : T) := (↥(L.mask t \ L.next d t) → Bool)
abbrev Views (d : G) := Σ t : T, L.View d t
abbrev Parcels (d : G) := Σ t : T, L.Free d t × L.View d t

def cross (d : G) (t : T) := crossing (L.mask t) (L.next d t)

theorem count_view (d : G) (t : T) :
    Fintype.card (L.View d t) = 2^(Fintype.card I - L.cross d t) :=
  compatible_pair_count (L.equal_size d t)

omit [Fintype I] in
theorem count_free (d : G) (t : T) :
    Fintype.card (L.Free d t) = 2^L.cross d t := by
  unfold Free
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,missing_card (L.equal_size d t)]
  rfl

def view (d : G) (w : Word T I) : L.Views d :=
  ⟨w.1,observe (L.mask w.1) (L.next d w.1) w.2⟩

def pack (d : G) : L.Parcels d ≃ Word T I :=
  (Equiv.sigmaCongrRight (fun t : T =>
    (Equiv.prodComm _ _).trans (splitEquiv (L.mask t) (L.next d t)).symm)).trans
      (Equiv.sigmaEquivProd T (I → Bool))

theorem view_fixed (d : G) (w w' : Word T I) (hw : L.move d w = w)
    (hw' : L.move d w' = w') (he : L.view d w = L.view d w') : w = w' := by
  obtain ⟨t,x⟩ := w
  obtain ⟨u,y⟩ := w'
  have h : t = u := congrArg Sigma.fst he
  subst u
  have ht : L.shift d + t = t := congrArg Prod.fst hw
  have hx : x ∘ (L.turn d).symm = x := congrArg Prod.snd hw
  have hy : y ∘ (L.turn d).symm = y := congrArg Prod.snd hw'
  have obs : observe (L.mask t) (L.next d t) x = observe (L.mask t) (L.next d t) y :=
    eq_of_heq (Sigma.mk.inj (show (⟨t, observe _ _ x⟩ : L.Views d) = ⟨t, observe _ _ y⟩ from he)).2
  refine Prod.ext rfl (funext fun i => ?_)
  change x i = y i
  by_cases h : i ∈ L.mask t
  · have m : (L.turn d).symm i ∈ L.next d t := by
      rw [next_mem,Equiv.apply_symm_apply,ht]; exact h
    exact (congrFun hx i).symm.trans ((congrFun (congrArg (fun a => a.val.2) obs) ⟨_,m⟩).trans
      (congrFun hy i))
  · exact congrFun (congrArg (fun a => a.val.1) obs) ⟨_,mem_compl.mpr h⟩

abbrev Orbits := @Orbit.Classes G (Word T I) _ L.action
def orbitCount := Nat.card L.Orbits

variable [Fintype T] [Fintype G]

theorem count_orbits :
    L.orbitCount * Fintype.card G ≤ ∑ d : G, ∑ t, 2^(Fintype.card I - L.cross d t) := by
  let : AddAction G (Word T I) := L.action
  let : Fintype (Orbit.Classes G (Word T I)) := Fintype.ofFinite _
  have he := Orbit.count L.view L.view_fixed
  change Nat.card (Orbit.Classes G (Word T I)) * _ ≤ _
  rw [Nat.card_eq_fintype_card]
  exact he.trans_eq (sum_congr rfl fun d _ => by
    unfold Views
    rw [Fintype.card_sigma]
    exact sum_congr rfl fun t _ => L.count_view d t)

end Layout
end BOne
