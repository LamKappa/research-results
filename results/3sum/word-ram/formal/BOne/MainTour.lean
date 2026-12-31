import BOne.MainOne

/- Adapted from Word3/MainTour.lean in W1 for the B1 integer design. -/

/-! The outer descending sweep is driven by a computed word. Its
counter is both the ordinal of the physical archive slot and the
encoding of the pattern passed to selection and decoding. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable {j : Turn T w N K}
variable {u : Input T w N K}

structure Booted (u : Input T w N K) (D : Device) (s : Store) : Prop where
  live : (Setup.live T w).ready u.x D s
  room : volume u.x ≤ D.words

theorem Booted.stable (r : Booted u D s) (e : Keep s y 18 (Setup.front u.x)) :
    Booted u D y :=
  ⟨(Setup.live T w).stable r.live e,r.room⟩

def board (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) : Context (Input T w N K) where
  n u := u.x.n
  first := 18
  fence u := Setup.front u.x
  ready := Booted
  stable := Booted.stable

def count (u : Input T w N K) := BOne.Resolve.carries κ u.x.n

theorem count_read (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) : NatFast (board T w N K) count := by
  have r : Embeds (board T w N K) (Setup.source T w) Input.x :=
    ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.live.1⟩
  exact NatFast.change (((Setup.raw T w).insideBOne.pull r).capacity 2) (fun _ => rfl)

structure History (u : Input T w N K) (D : Device) (i : ℕ) (s : Store) : Prop where
  init : Booted u D s
  bank : suffix u.x i s

theorem History.stable {i : ℕ} (h : History u D i s) (e : Keep s y 18 (Setup.front u.x)) :
    History u D i y :=
  ⟨h.init.stable e,BOne.Resolve.Suffix.move h.bank
    (fun _ l _ => e _ (.inr (((front u.x).trans (above u.x 9)).trans l)))⟩

def tour (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) : Tour (board T w N K) count where
  state u D _ i s := History u D i s
  change := History.stable
  start := fun {u _ _ _} r e => ⟨Booted.stable r e,BOne.Resolve.Suffix.start u.x _ _⟩

abbrev Ord (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :=
  Tour.Index (count (T:=T) (w:=w) (N:=N) (K:=K))

def atTurn (i : Ord T w N K) : Turn T w N K :=
  ⟨i.1.1,(BOne.Resolve.located i.1.1.x i.1.2 0).q⟩

theorem ordinal (i : Ord T w N K) : Columns.carryWord (atTurn i).q = i.1.2.val :=
  BOne.Resolve.located_word i.1.1.x i.1.2 0

theorem enter (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Embeds (tour T w N K).stage (start T w N K) atTurn := by
  refine ⟨fun _ => rfl,le_rfl,fun _ => rfl,?_⟩
  intro i D s h
  exact ⟨h.1.init.live,h.1.init.room,h.2.1.trans (congrArg (fun n : ℕ => (n : ℤ))
    (ordinal i).symm),h.2.2⟩

theorem advance {i : Ord T w N K}
    (h : (tour T w N K).stage.ready i D s) (r : Finished (atTurn i) D s y) :
    (tour T w N K).next i D s y := by
  have a := r.advance
  rw [ordinal i] at a
  exact ⟨⟨⟨r.enter.live,r.enter.room⟩,a h.1.bank⟩,r.enter.carry.trans
    (congrArg (fun n : ℕ => (n : ℤ)) (ordinal i)),r.enter.one⟩

def allCost (u : Input T w N K) := count u * (per u.x + 1)

attribute [local irreducible] per cost

theorem sweep (P : Picker T w) (hn : P.N ≤ N) (A : Terminal T w (U κ p w)) :
    Does (board T w N A.K) allCost (fun u D _ y => History u D 0 y) := by
  have r := (single P hn A).extend (enter T w N A.K)
  have step : Does (tour T w N A.K).stage (fun i => per i.1.1.x)
      (tour T w N A.K).next := by
    apply r.imp
    exact fun h k => advance h k
  unfold allCost
  have loop := (tour T w N A.K).fixed (L:=fun u => per u.x) (count_read T w N A.K) step
  apply loop.imp
  exact fun _ r => r

end BOne.Main
