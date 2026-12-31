import BOne.Block

/-!
A reverse view recovers the supplier row and the *physical* source bits
of the receiver. Aliasing of the numerical high digit is harmless.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne
open Finset Word3.Orbit

variable {T I G H E U : Type} [AddCommGroup T] [AddCommGroup G]
  [Fintype I] [DecidableEq I] [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
  {L : BOne.Layout T I G}

namespace Layout

def rowPart (L : BOne.Layout T I G) (w : Word T I) : Word T I :=
  (w.1,fun i => if i ∈ L.mask w.1 then false else w.2 i)

def srcPart (L : BOne.Layout T I G) (w : Word T I) : Word T I :=
  (w.1,fun i => if i ∈ L.mask w.1 then w.2 i else false)

omit [Fintype I] in
theorem both {w v : Word T I} (ha : L.rowPart w = L.rowPart v)
    (hb : L.srcPart w = L.srcPart v) : w = v := by
  obtain ⟨t,x⟩ := w
  obtain ⟨u,y⟩ := v
  have h : t = u := congrArg Prod.fst ha
  subst u
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i ∈ L.mask t
  · simpa [srcPart,hi] using congrFun (congrArg Prod.snd hb) i
  · simpa [rowPart,hi] using congrFun (congrArg Prod.snd ha) i

theorem same_view {d : G} {w v : Word T I} (h : L.view d w = L.view d v) :
    L.rowPart w = L.rowPart v ∧ L.srcPart (L.move d w) = L.srcPart (L.move d v) := by
  obtain ⟨t,x⟩ := w
  obtain ⟨u,y⟩ := v
  have ht : t = u := congrArg Sigma.fst h
  subst u
  have obs : observe (L.mask t) (L.next d t) x = observe (L.mask t) (L.next d t) y :=
    eq_of_heq (Sigma.mk.inj (show (⟨t, observe _ _ x⟩ : L.Views d) = ⟨t, observe _ _ y⟩ from h)).2
  constructor
  · refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : i ∈ L.mask t
    · simp [rowPart,hi]
    · have e : x i = y i := congrFun (congrArg (fun a => a.val.1) obs) ⟨i,mem_compl.mpr hi⟩
      simp [rowPart,hi,e]
  · refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : i ∈ L.mask (L.shift d+t)
    · have he : (L.turn d).symm i ∈ L.next d t := by
        rw [next_mem,Equiv.apply_symm_apply];exact hi
      have e : x ((L.turn d).symm i) = y ((L.turn d).symm i) :=
        congrFun (congrArg (fun a => a.val.2) obs) ⟨_,he⟩
      simp [srcPart,move,hi,e]
    · simp [srcPart,move,hi]

theorem Decoder.same_row (D : L.Decoder H E U) {w v : Word T I}
    (h : L.rowPart w = L.rowPart v) : (D.point w).1 = (D.point v).1 := by
  obtain ⟨t,x⟩ := w
  obtain ⟨u,y⟩ := v
  have ht : t = u := congrArg Prod.fst h
  subst u
  refine congrArg (fun r => r + D.base t) (sum_congr rfl fun i _ => ?_)
  by_cases hi : i ∈ L.mask t
  · simp [D.first_support _ _ hi]
  · have he : x i = y i := by
      simpa [rowPart,hi] using congrFun (congrArg Prod.snd h) i
    simp [he]

theorem back {d : G} {w v : Word T I} (h : L.view (-d) (L.move d w) =
    L.view (-d) (L.move d v)) :
    L.rowPart (L.move d w) = L.rowPart (L.move d v) ∧ L.srcPart w = L.srcPart v := by
  obtain ⟨ha,hb⟩ := same_view h
  rw [← move_add,← move_add,neg_add_cancel,no_move,no_move] at hb
  exact ⟨ha,hb⟩

end Layout

namespace Block
variable (B : Block L H E U)

def canonical (w : BOne.Layout.Word T I) :=
  L.rowPart w = L.rowPart (B.put ((B.decode.point w).1,0))

theorem canonical_put (p : Pt H E U) : B.canonical (B.put p) := by
  obtain ⟨r,a⟩ := p
  rw [canonical,B.inverse]
  refine Prod.ext (B.same_tag _ _ _) (funext fun i => ?_)
  simp only [Layout.rowPart,← B.same_tag r a 0]
  split
  · rfl
  · rename_i hi;exact B.same_row r a 0 i hi

theorem from_reverse {w v : BOne.Layout.Word T I} {d : G}
    (hw : B.canonical w) (hv : B.canonical v)
    (old : (B.decode.point w).1 = (B.decode.point v).1)
    (back : L.view (-d) (L.move d w) = L.view (-d) (L.move d v)) :
    w = v := by
  have hr : L.rowPart w = L.rowPart v := by
    unfold canonical at hw hv
    rw [hw,hv,old]
  exact Layout.both hr (Layout.back back).2

end Block
end BOne
