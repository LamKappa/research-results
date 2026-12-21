import Word3.OfferRows
import Word3.BatchCost

/-! One concrete program image and one finite alphabet numbering work
for every tail length. The panel starts at the address in word zero. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Panel
open Stream.Rates ReadTable Orbit Probe Probe.Axes Grouped Finset
open scoped Classical
variable {p m k v e d j : ℕ} [Fact p.Prime]
open Ram

structure Engine {κ p m k : ℕ} [Fact p.Prime] (T : Routes.Kit κ p m k) where
  i : ℕ
  j : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  o : ℕ
  alpha : Coding p m k i j a b c o
  core : Image p m k i j a b c o
  checks : Realizes T.toStock alpha core

variable {κ B : ℕ} {T : Routes.Kit κ p m k}

theorem equip (T : Routes.Kit κ p m k) : Nonempty (Engine T) := by
  obtain ⟨i,t,a,b,c,o,⟨h⟩⟩ := coding_exists p m k
  obtain ⟨z,hz⟩ := realize T.toStock h
  exact ⟨i,t,a,b,c,o,h,z,hz⟩

namespace Engine

variable (E : Engine T)
def capacity (v e : ℕ) := volume p m k v E.i E.j E.a E.b E.c E.o e

def code := E.core.loadRelocated
def degree (w : ℕ) := E.core.loadDegree (2+w) (2+(2+w))
def ticks (v e c : ℕ) := 32*loadedTime p m k E.a E.b E.c v e c

variable {X : Type}
def addresses (F : X → flat k v → FKey p m) {c : ℕ}
    (rows : Fin c → Record p m k v e X) (t : ℕ) :=
  if h : t < c then recordAddr E.alpha F (rows ⟨t,h⟩) else 0

structure Prepared {l r : ℕ} (v e B : ℕ) (mem : Store)
    (F : X → flat k v → FKey p m)
    (u : Dual l r (LeftKey p m k v e) (UnshiftedKey p m k v e X)) : Prop where
  base : mem 0 = (B:ℤ)
  depth : mem B = (v:ℤ)
  tail : mem (B+1) = (e:ℤ)
  size : mem (B+2) = (E.capacity v e:ℤ)
  count : mem (B+3) = ((l+r:ℕ):ℤ)
  items : Trie.Batch.Installed (Relocate.view B mem) (E.capacity v e) (l+r)
    (E.addresses F u.rows) u.weight

end Engine

def signalAt (T : Routes.Kit κ p m k) (L : Layer p m k v d e)
    (fa fb : ℤ → ℤ) (r : Delta p m k v) (g : Direct p d) (τ : Origin d)
    (hj : j ≤ ell p d) (s : Binary (ell p d-j)) (F : Binary j → flat k v → FKey p m) :=
  ReadTable.eval T.toStock (T.prime.axes (Fin e))
    (Post.leftBank (Probe.mass L.left L.x fa g) r)
    (fun l t => Post.rightBank (rightTable L.right L.y fb g τ hj s t) r l) F

end Word3.Panel
