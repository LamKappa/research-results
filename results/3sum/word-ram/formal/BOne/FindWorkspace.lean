import BOne.FindSieve

/- Adapted from Word3/ResolveWorkspace.lean in W1 for the B1 integer design. -/

/-! The shared carry workspace has two compacted lists and two inverse
    dictionaries. Its length is independent of the number of high cells. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {V : X → View T w}

variable {W : X → ℕ}

def cursorB (W n : ℕ) := W + (n+1)
def recordsA (W n : ℕ) := cursorB W n + (n+1)
def recordsB (W n : ℕ) := recordsA W n + pitch n
def stop (W n : ℕ) := recordsB W n + pitch n
def words (n : ℕ) := 2*(n+1) + 2*pitch n

theorem stop_eq (W n : ℕ) : stop W n = W + words n := by
  unfold stop words recordsB recordsA cursorB;omega

theorem order (W n : ℕ) :
    W ≤ cursorB W n ∧ cursorB W n ≤ recordsA W n ∧ recordsA W n ≤ recordsB W n ∧
    recordsB W n ≤ stop W n :=
  ⟨Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..⟩

def Lists (V : X → View T w) (W : X → ℕ) (C : Context X) (x : X) (u : Store) :=
  Sifted W (N:=fun x => (V x).inst.a) (fun x => (V x).removeA) x u ∧
  Sifted (fun x => cursorB (W x) (C.n x)) (N:=fun x => (V x).inst.b)
    (fun x => (V x).removeB) x u

def Indexes (V : X → View T w) (W : X → ℕ) (C : Context X) (x : X) (u : Store) :=
  Keyed C (fun x => recordsA (W x) (C.n x)) (N:=fun x => (V x).inst.a)
    (fun x => (V x).aCodes) x u ∧
  Keyed C (fun x => recordsB (W x) (C.n x)) (N:=fun x => (V x).inst.b)
    (fun x => (V x).bCodes) x u

def Stock (V : X → View T w) (W : X → ℕ) (C : Context X) (x : X) (u : Store) :=
  Lists V W C x u ∧ Indexes V W C x u

structure Build (C : Context X) (V : X → View T w) (W : X → ℕ) : Prop where
  data : Reads C V
  read : NatFast C W
  space : Area C W (fun x => stop (W x) (C.n x))

namespace Build
variable (b : Build C V W)
include b

theorem cursor : NatFast C (fun x => cursorB (W x) (C.n x)) :=
  b.read.add (b.data.raw.size.add (NatFast.const C 1))

theorem locA : NatFast C (fun x => recordsA (W x) (C.n x)) :=
  b.cursor.add (b.data.raw.size.add (NatFast.const C 1))

theorem locB : NatFast C (fun x => recordsB (W x) (C.n x)) :=
  b.locA.add (pitch_fast b.data.raw.size)

theorem top : NatFast C (fun x => stop (W x) (C.n x)) :=
  b.locB.add (pitch_fast b.data.raw.size)

theorem roomA (x : X) : W x+1+(V x).inst.a ≤ cursorB (W x) (C.n x) := by
  have := (b.data.raw.valid x).lengthA
  unfold cursorB;omega

theorem roomB (x : X) :
    cursorB (W x) (C.n x)+1+(V x).inst.b ≤ recordsA (W x) (C.n x) := by
  have := (b.data.raw.valid x).lengthB
  unfold recordsA;omega

theorem lists_stable :
    ArrayRun.Stable W (fun x => recordsA (W x) (C.n x)) (Lists V W C) :=
  by
    rintro x r y ⟨ha,hb⟩ e
    have ho := order (W x) (C.n x)
    exact ⟨sifted_stable b.roomA ha (fun _ h l => e _ h (l.trans_le ho.2.1)),
      sifted_stable b.roomB hb (fun _ h l => e _ (ho.1.trans h) l)⟩

theorem index_stable :
    ArrayRun.Stable (fun x => recordsA (W x) (C.n x)) (fun x => stop (W x) (C.n x))
      (Indexes V W C) := by
  rintro x r y ⟨ha,hb⟩ e
  have ho := order (W x) (C.n x)
  exact ⟨keyed_stable (B:=fun x => recordsA (W x) (C.n x)) b.data.labelsA ha
      (fun _ h l => e _ h (l.trans_le ho.2.2.2)),
    keyed_stable (B:=fun x => recordsB (W x) (C.n x)) b.data.labelsB hb
      (fun _ h l => e _ (ho.2.2.1.trans h) l)⟩

theorem stable : ArrayRun.Stable W (fun x => stop (W x) (C.n x)) (Stock V W C) := by
  rintro x r y ⟨ha,hb⟩ e
  have ho := order (W x) (C.n x)
  exact ⟨b.lists_stable ha (fun _ h l => e _ h (l.trans_le (ho.2.2.1.trans ho.2.2.2))),
    b.index_stable hb (fun _ h l => e _ ((ho.1.trans ho.2.1).trans h) l)⟩

end Build
end BOne.Resolve
