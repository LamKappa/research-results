import DD.Early.Partition
import DD.Late.Arm
/-! The lower part of a child's remaining-length layer can be read
as a two-leaf event. The upper part may still fund (6). -/
namespace DD.Early.Site
open KSum Twig Budget Price Finset Clock
noncomputable section
variable {V ι : Type}

def lowL (c : Site V) := max 0 (c.v'-c.z)
def lowR (c : Site V) := max 0 (c.u-c.z)
def upperL (c : Site V) (h : ℝ) := min h (max 0 (c.u-c.z))
def upperR (c : Site V) (h : ℝ) := min h (max 0 (min c.left c.v' - c.z))
def patchL (c : Site V) (h : ℝ) :=
  if Late.cherry c.i then max 0 (c.upperL h - c.lowL) else 0
def patchR (c : Site V) (h : ℝ) :=
  if Late.cherry c.j then max 0 (c.upperR h - c.lowR) else 0
def patch (c : Site V) (h : ℝ) := c.patchL h + c.patchR h

def highPay (c : Site V) (l h : ℝ) :=
  E*max 0 (c.V'-h) + (9/100)*max 0 (l-c.U) + (1/10)*c.patch l

variable [DecidableEq V]

structure Readout (c : Site V) (h l r : ℝ) (v : V) : Prop where
  mem : v ∈ labels c.tree
  ln : 0 ≤ l
  order : l ≤ r
  floor : r ≤ h
  cap : r ≤ c.U
  eq : r-l = c.patch h
  yes : ∀ S, l < r → v ∈ S → r ≤ c.after S
  no : ∀ S, l < r → v ∉ S → c.after S ≤ l

variable {c : Site V} {A : World V ι} {l r h w : ℝ} {v : V}
namespace OK
variable (ok : c.OK A)
include ok

omit ok in
theorem after_le {S} {a : ℝ} (hx : c.sumY S ≤ a) :
    c.after S ≤ max 0 (a-c.z) :=
  max_le_max le_rfl (sub_le_sub_right ((min_le_right ..).trans hx) _)

theorem higher_left {S} (p : trigger c.i ∈ S) :
    c.upperL h ≤ c.after S := by
  have x : Y c.i c.a S = c.u := locked ok.part.left ok.part.legal.2.1 p
  have n : 0 ≤ Y c.j c.b S :=
    (carry_range S ok.part.right.sorted ok.part.right.legal ok.part.legal.2.2.2).1
  have g : c.u ≤ c.sumY S := x.ge.trans (le_add_of_nonneg_right n)
  exact (min_le_right ..).trans (max_le_max le_rfl (sub_le_sub_right (le_min ok.k_i g) _))

theorem higher_right {S} (p : trigger c.j ∈ S) :
    c.upperR h ≤ c.after S := by
  have x : Y c.j c.b S = c.v' := locked ok.part.right ok.part.legal.2.2.2 p
  have n : 0 ≤ Y c.i c.a S :=
    (carry_range S ok.part.left.sorted ok.part.left.legal ok.part.legal.2.1).1
  have g : c.v' ≤ c.sumY S := x.ge.trans (le_add_of_nonneg_left n)
  exact (min_le_right ..).trans (max_le_max le_rfl (sub_le_sub_right
    (le_min ok.k_j ((min_le_right ..).trans g)) _))

theorem read (hn : 0 ≤ h) : ∃ l r v, Readout c h l r v := by
  have i := ok.part.left
  have j := ok.part.right
  have a := ok.part.legal.2.1
  have b := ok.part.legal.2.2.2
  have zero (q : c.patch h = 0) : ∃ l r v, Readout c h l r v :=
    ⟨0,0,c.first,c.both_full.1,le_rfl,le_rfl,hn,le_max_left ..,by rw [q,sub_self],
      fun _ w => (lt_irrefl _ w).elim, fun _ w => (lt_irrefl _ w).elim⟩
  have upper : c.upperR h ≤ c.lowL :=
    (min_le_right ..).trans (max_le_max le_rfl (sub_le_sub_right (min_le_right ..) _))
  by_cases xl : Late.cherry c.i ∧ c.lowL < c.upperL h
  · have t := xl.2.trans_le (min_le_right ..)
    have off : c.patchR h = 0 := by
      rw [patchR];split
      · exact max_eq_left (sub_nonpos.mpr (upper.trans t.le))
      · rfl
    refine ⟨c.lowL,c.upperL h,trigger c.i,on_left c,le_max_left ..,xl.2.le,
      min_le_left ..,(min_le_right ..).trans (max_le_max le_rfl (sub_le_sub_right ok.k_i _)),
      ?_,fun _ _ hx => ok.higher_left hx,?_⟩
    · rw [patch,off,add_zero,patchL,ite_eq_left xl.1,max_eq_right (sub_nonneg.mpr xl.2.le)]
    · intro S _ y
      have z := free i a y
      rw [Late.cherry_height xl.1 i.legal a] at z
      have j' : Y c.j c.b S ≤ c.v' := (carry_range S j.sorted j.legal b).2
      have x : c.sumY S ≤ c.v' := by
        change Y c.i c.a S + Y c.j c.b S ≤ _
        linarith
      exact after_le x
  have off : c.patchL h = 0 := by
    rw [patchL];split
    · rename_i e
      exact max_eq_left (sub_nonpos.mpr (le_of_not_gt fun g => xl ⟨e,g⟩))
    · rfl
  by_cases xr : Late.cherry c.j ∧ c.lowR < c.upperR h
  · refine ⟨c.lowR,c.upperR h,trigger c.j,on_right c,le_max_left ..,xr.2.le,
      min_le_left ..,(min_le_right ..).trans (max_le_max le_rfl (sub_le_sub_right ok.k_j _)),
      ?_,fun _ _ hx => ok.higher_right hx,?_⟩
    · rw [patch,off,zero_add,patchR,ite_eq_left xr.1,max_eq_right (sub_nonneg.mpr xr.2.le)]
    · intro S _ y
      have z := free j b y
      rw [Late.cherry_height xr.1 j.legal b] at z
      have i' : Y c.i c.a S ≤ c.u := (carry_range S i.sorted i.legal a).2
      have x : c.sumY S ≤ c.u := by
        change Y c.i c.a S + Y c.j c.b S ≤ _
        linarith
      exact after_le x
  apply zero;rw [patch,off,zero_add,patchR]
  split
  · rename_i e
    exact max_eq_left (sub_nonpos.mpr (le_of_not_gt fun g => xr ⟨e,g⟩))
  · rfl
end OK
end
end DD.Early.Site
