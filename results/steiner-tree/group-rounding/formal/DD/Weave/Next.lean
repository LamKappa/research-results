import DD.Weave.Measured
import DD.Weave.Gear
import DD.Weave.Wallet
namespace DD.Weave
open Tile Tile.Kind Price Early KSum Finset Budget Twig
noncomputable section

variable {V ι : Type} [DecidableEq V]

def descend (a : Job) (t : BTree V) (w L : ℝ) : Note :=
  if a.j == C then zero
  else ⟨a.toRole.next a.way,if a.j == Z then Weave.aperture (Late.near t w) L else 0⟩

theorem old (a : Role) : a.age ≤ 2 := by rw [Role.age];split_ifs <;> decide
theorem gift (r : Role) :
    ((r.age : ℝ)/2) = if r.relay then (r.share:ℝ) else 0 := by
  unfold Role.age Role.share
  split_ifs <;> norm_num

namespace Wire
variable {A : World V ι} {c : Site V} {t : BTree V} {p w L : ℝ} {n : Note} {z : V}
variable (r : Wire A c z t w)
include r

theorem pin :
    let Y := Late.near t w
    let q := Weave.aperture Y (mate c)
    let j := pick (innerGap c t w) Y
    q*Y = innerGap c t w ∧ j < 6 ∧ (Tile.low j:ℝ) ≤ q ∧ q ≤ Tile.roof j := by
  obtain ⟨left,_,e,_⟩ := r.shape
  have up : c.left ≤ Late.near t w := r.close
  obtain ⟨m,n,h⟩ := aperture_spec r.head.x0 up left r.ratio e
  exact ⟨m,pick_fraction m n h (r.head.x0.trans up) (by intro u; simp [Weave.aperture,u])⟩

theorem child_note (p : ℝ) (n : Note) :
    let a := unaryCase A p c t w n
    Legal A p t w (mate c) (descend a t w (mate c)) := by
  intro a
  have j : a.j = tag A p t := rfl
  rw [descend]
  split
  · exact zero_ok ..
  rename_i hc
  have xt : a.j ≠ T := tag_inner _ _ r.inner
  have pr : a.j.plain := by
    cases e : a.j
    · exact (xt e).elim
    · exact (hc (by simp [e])).elim
    · rfl
    · rfl
  change proper a.j _ _ _ _
  rcases (show a.j=N ∨ a.j=Z by simpa [Kind.plain] using pr) with high|low
  · rw [high]
    by_cases f : a.ty = N
    · have h : a.way < 4 := by
        have u := r.split_rate (p:=p) n
        change a.way < a.unaries at u
        simpa [Role.unaries,high,f] using u
      have eq : a.toRole.next a.way = 14 + a.way := by simp [Role.next,f,high]
      rw [eq]
      obtain ⟨_,_,s,fr,out⟩ := high_slot h
      exact normal_note s fr out (by simp)
    · have eq : a.toRole.next a.way = 4 := by simp [Role.next,f,high]
      rw [eq]
      obtain ⟨s,fr,out⟩ := is_basic (k:=N) (t:=4) rfl (.inl (by decide))
      exact normal_note s fr out (by simp)
  · have e : tag A p t = Z := j.symm.trans low
    have eq : a.way = pick (innerGap c t w) (Late.near t w) := by
      dsimp only [a]
      simp [unaryCase,e]
    rw [low,Role.next,ite_eq_left (show (a.j == Z)=true by simp [low]),eq]
    have fee := r.pin
    obtain ⟨_,_,_,s,fr,stop⟩ := low_slot (old a.toRole) fee.2.1 fee.2.2.1 fee.2.2.2
    apply normal_note s fr stop
    dsimp only
    rw [fee.1]
    obtain ⟨_,_,left,_⟩ := r.shape
    rcases left with f|f
    · rw [innerGap,f,sub_self];exact le_max_left ..
    · rw [f];exact le_max_right ..

end Wire
end
end DD.Weave
