import Word3.MainCore
import Word3.ColumnPrimary
import Word3.ColumnCommit
import Word3.InventoryRead

/-! Materialize the target representative array in a disjoint span.
Each word is recomputed by the existing first-index dictionary. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
open Probe.Link.Launch
variable {j : Turn T w N K}
def inst (j : Turn T w N K) := j.x.inst
def place (i : ℕ) (j : Turn T w N K) := ptr j.x i
def rep (j : Turn T w N K) := Columns.primary (inst j).C

theorem lower (j : Turn T w N K) (i : ℕ) : Setup.front j.x ≤ place i j :=
  (front j.x).trans (above j.x i)

theorem fitRep (j : Turn T w N K) :
    place 5 j + (inst j).c ≤ place 6 j :=
  (Nat.add_le_add_left ((short j.x).trans (narrow j.x)) _).trans
    (next_ptr j.x (by decide : 5 < 6))

def listReady (j : Turn T w N K) (s : Store) := Columns.RepArray s (place 5 j) (rep j)

structure Active (j : Turn T w N K) (D : Device) (s : Store) : Prop where
  good : Core j D s
  reps : listReady j s

theorem Active.move (h : Active j D s)
    (lo : ∀ i, i < 20 ∨ Setup.front j.x ≤ i → keepKey j i → y i = s i)
    (hi : ∀ i, place 5 j ≤ i → i < place 6 j → y i = s i) : Active j D y := by
  refine ⟨h.good.move lo,?_⟩
  intro i
  have lt := Nat.add_lt_add_left i.isLt (place 5 j)
  exact (hi _ (Nat.le_add_right ..) (lt.trans_le (fitRep j))).trans (h.reps i)

theorem Active.stable (h : Active j D s) (e : Keep s y 20 (Setup.front j.x)) : Active j D y :=
  h.move (fun _ l _ => e _ l) (fun _ l _ => e _ (.inr ((lower j _).trans l)))

def active (T : Routes.Kit κ p m k) (w N K : ℕ) : Context (Turn T w N K) where
  n j := j.x.n
  first := 20
  fence j := Setup.front j.x
  ready := Active
  stable := Active.stable

theorem readCore (T : Routes.Kit κ p m k) (w N K : ℕ) :
    Embeds (active T w N K) (Setup.live T w) (fun j => j.x) :=
  ⟨fun _ => rfl,(by decide : 18 ≤ 20),fun _ => rfl,fun h => h.good.enter.live⟩

theorem repFree (T : Routes.Kit κ p m k) (w N K : ℕ) :
    Fill.Free (core T w N K) (place 5) (fun j => (inst j).c) := by
  constructor
  · intro j D s h
    exact ⟨lower j _,(fitRep j).trans ((before_end j.x 6 (by decide)).trans h.enter.room)⟩
  · intro j D s y h e
    exact Core.move h (fun i _ hi => e i (.inl
      ((low hi).trans_le (monotone _ (by decide : 1 ≤ 5)))))

def Copied : Goal (Turn T w N K) :=
  fun j D s y => Active j D y ∧ tailSafe j s y

theorem copy (T : Routes.Kit κ p m k) (w N K : ℕ) :
    Does (core T w N K) (fun j => (inst j).c) Copied := by
  have h := coreBack T w N K
  have e := (Setup.back T w).chain h
  have f := (Setup.dictionaries T w).chain h
  apply (Columns.primary_fill ((Setup.raw T w).pull e)
    ((Setup.firstC T w).pull f) (e.nat (ptr_read T w 5)) (repFree T w N K)).imp
  intro j D s y _ r
  refine ⟨⟨r.1,r.2.2⟩,?_⟩
  intro i hi
  exact r.2.1 i (.inr ((lower j 8).trans hi)) (.inr
    ((fitRep j).trans ((monotone j.x (by decide : 6 ≤ 8)).trans hi)))

end Word3.Main
