import Word3.ProbeSlot
import Word3.ProbeReceive

/-! An alternative direct address has at most one valid provider in the
old serial slot. The assertion is also used when the proposed new word
fails its inverse or lightness test. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe.Phys
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {G T H A J I : Type} {k n : ℕ}
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I n k) (g : Binary n) (t : I → Tag k)

open Offers

omit [Fintype T] [DecidableEq T] [DecidableEq A] [DecidableEq J] [AddCommGroup T] in
theorem address_identifies (L : Serial p b) (z v : Mark G k) (s : Label k)
    (hz : provider p b z) (hv : provider p b v)
    (he : key L v = (headOf p b z,serial L z,label b z + s)) :
    v = ((z.1+s.2),move b.design.1 s.1 z.2) := by
  obtain ⟨hh,hs,hn,ht⟩ : headOf p b v = headOf p b z ∧ serial L v = serial L z ∧
      number b.design.1 v.2 = number b.design.1 z.2 + s.1 ∧ v.1 = z.1+s.2 := by
    obtain ⟨ha,hb'⟩ := Prod.mk.inj he
    obtain ⟨hk,hl⟩ := Prod.mk.inj hb'
    exact ⟨ha,hk,congrArg Prod.fst hl,congrArg Prod.snd hl⟩
  have hm : rep b.design.1 v.2 ∈ stemSet p b (headOf p b v) := rep_mem p hv.2.1 hv.2.2
  have hz' : rep b.design.1 z.2 ∈ stemSet p b (headOf p b z) := rep_mem p hz.2.1 hz.2.2
  unfold serial at hs
  rw [hh] at hm hs
  exact Prod.ext ht (address_shift s.1 (L.inj _ hm hz' hs) hn)

omit [Fintype T] [DecidableEq T] [DecidableEq A] [DecidableEq J] [AddCommGroup T] in
theorem advance_key (L : Serial p b) (z : I → Mark G k) (hz : Active p b z) :
    Post.heads p b (advance b R g z) = Post.heads p b z ∧
    Post.slots L (advance b R g z) = Post.slots L z ∧
    Post.labels b (advance b R g z) = Post.labels b z + action R g := by
  have he : Post.heads p b (advance b R g z) = Post.heads p b z := by
    funext i
    exact header_move _ _ _ _ _
  refine ⟨he,?_,?_⟩
  · funext i
    change L.ix (Post.heads p b (advance b R g z) i)
      (rep b.design.1 (move b.design.1 _ (z i).2)) = _
    rw [he,rep_move]
    rfl
  · funext i
    exact Prod.ext ((hz i).2.1.address_move _) rfl

omit [Fintype T] [DecidableEq T] [DecidableEq A] [DecidableEq J] [AddCommGroup T] in
theorem active_advance (L : Serial p b) (z : I → Mark G k) (hz : Active p b z)
    (a : I → A) (u : Hi I H A) (v : Band I T J)
    (ha : Post.active L (Post.heads p b z) (Post.slots L z)
      (Post.labels b z + action R g) a u v) :
    Active p b (advance b R g z) := by
  intro i
  obtain ⟨q,hq,hk,_⟩ := ha i
  have he : q = advance b R g z i :=
    address_identifies p b L (z i) q (action R g i) (hz i) hq hk
  exact he ▸ hq

variable {Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

omit [DecidableEq A] in
theorem advance_line (L : Serial p b) (z : I → Mark G k) (hz : Active p b z)
    (x y : Hi I H A → Band I T J → Y → ℤ) (w : Y) :
    line (Post.active L (Post.heads p b z) (Post.slots L z) (Post.labels b z + action R g))
      (Post.leftBank x (offsets b ids) (Post.heads p b z))
      (Post.rightBank y (offsets b ids)) w =
    if Active p b (advance b R g z) then
      let v := entries p b ids (advance b R g z)
      slot (x (first v)) (y (-snd v)) (row v).2 w
    else 0 := by
  by_cases hv : Active p b (advance b R g z)
  · obtain ⟨hh,hs,hl⟩ := advance_key p b R g L z hz
    rw [ite_eq_left hv,←hl,←hs,←hh]
    exact Post.exact_item L _ hv (offsets b ids) x y w
  · rw [ite_eq_right hv,line]
    exact sum_eq_zero fun a _ => sum_eq_zero fun u _ => sum_eq_zero fun d _ =>
      sum_eq_zero fun d' _ => ite_eq_right fun h =>
        hv (active_advance p b R g L z hz a u (d+d') h)

end Word3.Probe.Phys
