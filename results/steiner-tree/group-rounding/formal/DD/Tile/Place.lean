import DD.Tile.Twins
namespace DD.Tile
open Finset

theorem Weights.congr {j : ℕ} {t r q : ℝ} {v w : ℕ → ℝ}
    (a : Weights j t r q v) (zero : ∀ i, ¬i < (mesh j).length → w i = 0)
    (eq : ∀ i < (mesh j).length, w i = v i) : Weights j t r q w := by
  have te (f : Point → ℝ) : total (mesh j) w f = total (mesh j) v f :=
    sum_congr rfl fun i hi => by rw [eq i (mem_range.mp hi)]
  have nn (i) : 0 ≤ w i := by
    by_cases h : i < (mesh j).length
    · rw [eq i h];exact a.nn i
    · rw [zero i h]
  refine ⟨nn,(te _).trans a.mass,(te _).trans a.rise,(te _).trans a.gap,?_,?_⟩
  · exact fun c hc f hf => (te _).trans (a.abs c hc f hf)
  · intro c hc
    exact (a.sign c hc).imp
      (fun u i hi h => (eq i hi).trans (u i hi h))
      (fun u i hi h => (eq i hi).trans (u i hi h))

namespace Signal
open Kind

/-- These hypotheses come from measured lengths. They are independent of
the signs of the target row or of any auxiliary realization. -/
structure Measured (a : Job) (b : Geo) : Prop extends Geo.Legal b where
  lowBound : (low a.panel:ℝ)*b.t ≤ b.q
  highBound : b.q ≤ (roof a.panel:ℝ)*b.t
  band : a.unary → a.j = Z → a.way < 6 ∧
    (low a.way:ℝ)*b.y ≤ b.g ∧ b.g ≤ (roof a.way:ℝ)*b.y

structure Surface (a : Job) (b : Geo) (s : ℕ → ℝ) : Prop where
  cone : Orthant s
  root : (first a).Stamped s b.t b.r b.q
  sub : a.unary → (next a).Stamped s b.y b.v (if a.j == Z then b.g else 0)
  i : ¬a.unary → leftP.Stamped s b.x b.u 0
  j : ¬a.unary → rightP.Stamped s b.y b.v 0

noncomputable def stuff (s p i j : ℕ → ℝ) (u : Bool) (n : ℕ) : ℝ :=
  if n < 48 then s n else if n < 78 then p (n-48)
  else if u || n < 85 then i (n-78) else j (n-85)

theorem place {a : Job} {b : Geo} (m : Measured a b) (s : ℕ → ℝ) :
    ∃ v : ℕ → ℝ, Surface a b v ∧ ∀ i < 48, v i = s i := by
  obtain ⟨p,hp⟩ := weights a.toRole.panel_good m.toLegal.r0 m.toLegal.rt m.lowBound m.highBound
  have hh : ∃ i j : ℕ → ℝ, (∀ h, 0 ≤ i h) ∧ (∀ h, 0 ≤ j h) ∧
      (a.unary → a.subpanel ≤ 6 ∧ Weights a.subpanel b.y b.v (if a.j == Z then b.g else 0) i) ∧
      (¬a.unary → Weights 6 b.x b.u 0 i ∧ Weights 6 b.y b.v 0 j) := by
    by_cases u : a.unary
    · have hl : a.subpanel ≤ 6 ∧
          (low a.subpanel:ℝ)*b.y ≤ (if a.j == Z then b.g else 0) ∧
          (if a.j == Z then b.g else 0) ≤ (roof a.subpanel:ℝ)*b.y := by
        by_cases h : a.j = Z
        · obtain ⟨e,p,q⟩ := m.band u h
          simpa only [Job.subpanel,h,BEq.rfl,ite_true] using And.intro e.le (And.intro p q)
        · simp [Job.subpanel,h,low,roof]
      obtain ⟨i,hi⟩ := weights hl.1 m.v0 m.vy hl.2.1 hl.2.2
      exact ⟨i,fun _ => 0,hi.nn,fun _ => le_rfl,fun _ => ⟨hl.1,hi⟩,fun h => (h u).elim⟩
    · obtain ⟨i,hi⟩ := weights (le_refl 6) m.u0 m.ux (q:=0)
          (by simp [low]) (by simp [roof])
      obtain ⟨j,hj⟩ := weights (le_refl 6) m.v0 m.vy (q:=0)
          (by simp [low]) (by simp [roof])
      exact ⟨i,j,fun n => hi.nn n,fun n => hj.nn n,fun h => (u h).elim,fun _ => ⟨hi,hj⟩⟩
  obtain ⟨i,j,h1,h2,single,dual⟩ := hh
  let v := stuff s p i j a.unary
  have nn (n : ℕ) (z : 48 ≤ n) : 0 ≤ v n := by
    dsimp only [v,stuff]
    rw [ite_eq_right (not_lt.mpr z)]
    split
    · exact hp.nn _
    split
    · exact h1 _
    · exact h2 _

  have nil (p : Pane) (i : ℕ) (h : ¬i < (mesh p.band).length) : p.cells v i = 0 := by
    rw [Pane.cells,ite_eq_right h]
  refine ⟨v,⟨fun n h _ => nn n h,?_,?_,?_,?_⟩,
    fun n h => by simp only [v,stuff,ite_eq_left h]⟩
  · apply hp.congr (nil (first a))
    intro n hn
    have ha := hn.trans_le (pass a.toRole.panel_good).1
    rw [Pane.cells,ite_eq_left (show n < (mesh (first a).band).length from hn)]
    simp [v,stuff,first,ncell,Nat.mod_eq_of_lt (show 48+n<112 by omega),
      show 48+n<78 by omega]
  · intro u
    obtain ⟨hj,wi⟩ := single u
    apply wi.congr (nil (next a))
    intro n hn
    have ha := hn.trans_le (pass hj).1
    rw [Pane.cells,ite_eq_left (show n < (mesh (next a).band).length from hn)]
    simp [v,stuff,next,ncell,Nat.mod_eq_of_lt (show 78+n<112 by omega),
      show ¬78+n<78 by omega,show ¬78+n<48 by omega,u]
  · intro u
    apply (dual u).1.congr (nil leftP)
    intro n hn
    have hh : n < 7 := hn
    rw [Pane.cells,ite_eq_left (show n < (mesh leftP.band).length from hn)]
    simp [v,stuff,leftP,ncell,Nat.mod_eq_of_lt (show 78+n<112 by omega),
      show ¬78+n<78 by omega,show ¬78+n<48 by omega,show 78+n<85 by omega]
  · intro u
    apply (dual u).2.congr (nil rightP)
    intro n hn
    have hh : n < 7 := hn
    rw [Pane.cells,ite_eq_left (show n < (mesh rightP.band).length from hn)]
    simp [v,stuff,rightP,ncell,Nat.mod_eq_of_lt (show 85+n<112 by omega),
      show ¬85+n<78 by omega,show ¬85+n<48 by omega,show ¬85+n<85 by omega,u]
end Signal
end DD.Tile
