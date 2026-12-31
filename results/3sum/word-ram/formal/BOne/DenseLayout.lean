import BOne.TargetSeries

/-! The numerical layout of all output queries of one layer. Order
the whole query word, without assuming a canonical decomposition of
the input weights across coordinates. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 12288
set_option maxRecDepth 8700
set_option maxHeartbeats 680000
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size
variable {p m s : ℕ} [Fact p.Prime]

abbrev Digit (p m : ℕ) := Site (H p m) (E p m) × H p m
abbrev Row (p m s : ℕ) := Fin s → Digit p m
def arity (p m : ℕ) [Fact p.Prime] := Fintype.card (Digit p m)
def card (p m s : ℕ) [Fact p.Prime] := arity p m ^ s

def pack (z : PairSite p m s) (y : GridHigh p m s) : Row p m s :=
  fun i => ((z.1 i,z.2 i),y i)
def loc (v : Row p m s) : PairSite p m s := (fun i => (v i).1.1,fun i => (v i).1.2)
def high (v : Row p m s) : GridHigh p m s := fun i => (v i).2

def numbering (p m s : ℕ) [Fact p.Prime] : Row p m s ≃ Fin (card p m s) :=
  Numbering.vectors (Fintype.equivFin (Digit p m)) s

def raw (D : Seven.Data p m s) (i : Fin (card p m s)) :=
  let v := (numbering p m s).symm i
  D.raw (loc v) (high v)

theorem exact (D : Seven.Data p m s) (z : PairSite p m s) (y : GridHigh p m s) :
    raw D (numbering p m s (pack z y)) = D.raw z y := by
  rw [raw,Equiv.symm_apply_apply]
  rfl

theorem size : card p m s ≤ Size.level p m s ^ memBits := by
  have e := query_size p m s
  have k : card p m s = QueryCount p m s := by
    unfold card arity QueryCount Digit
    rw [Fintype.card_fun,Fintype.card_fin]
  rw [k,Size.level,← pow_mul,Nat.mul_comm _ memBits]
  exact e

variable {X : Type} {C : Context X} {n : X → ℕ}

theorem encode (hn : Width C n) {z : (x : X) → PairSite p m (n x)}
    {y : (x : X) → GridHigh p m (n x)}
    (a : Series C (N:=n) (fun x => (z x).1)) (b : Series C (N:=n) (fun x => (z x).2))
    (c : Series C (N:=n) y) :
    NatFast C (fun x => (numbering p m (n x) (pack (z x) (y x))).val) :=
  ((a.pair b).pair c).pack_auto hn (Fintype.equivFin (Digit p m))

theorem decode (hn : Width C n) {i : (x : X) → Fin (card p m (n x))}
    (hi : NatFast C (fun x => (i x).val)) :
    Series C (N:=n) (fun x => (numbering p m (n x)).symm (i x)) := by
  apply Series.unpack (Fintype.card_pos (α:=Digit p m)) (Fintype.equivFin (Digit p m)) hn
  apply hi.change
  intro x
  exact congrArg Fin.val ((numbering p m (n x)).apply_symm_apply (i x)).symm

end BOne.Emitter
