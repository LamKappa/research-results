import BOne.GridLengths
import BOne.DenseLayout

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.GridLemma
open Word3 Word3.Ram BOne.Seven

/-! One length word and eight words per site in a fixed radix order. -/
variable {κ p m J b w s : ℕ} [Fact p.Prime] {T : Size.Parameters κ p m J b}
open Emitter
abbrev Symbol (p m : ℕ) := Site (H p m) (E p m)
def slots (p m s : ℕ) [Fact p.Prime] := Fintype.card (Symbol p m)^s

theorem symbol_size (p m : ℕ) [Fact p.Prime] :
    Fintype.card (Symbol p m) = p^(unit*m) := by
  simp only [Symbol,Site,H,E,Binary.Dg,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,←pow_add,←Nat.add_mul]
  rfl

theorem slots_eq (p m s : ℕ) [Fact p.Prime] : slots p m s=Size.largest p m s := by
  rw [slots,symbol_size,←pow_mul,Size.largest]

def siteIndex (z : PairSite p m s) : Fin (slots p m s) :=
  Numbering.vectors (Fintype.equivFin (Symbol p m)) s (fun i => (z.1 i,z.2 i))

def fromIndex (a : Fin (slots p m s)) : PairSite p m s :=
  let g := (Numbering.vectors (Fintype.equivFin (Symbol p m)) s).symm a
  (fun j => (g j).1,fun j => (g j).2)

theorem site_left (z : PairSite p m s) : fromIndex (siteIndex z)=z := by
  simp only [fromIndex,siteIndex,Equiv.symm_apply_apply]

theorem site_right (a : Fin (slots p m s)) : siteIndex (fromIndex a)=a := by
  simp only [fromIndex,siteIndex,Prod.mk.eta]
  exact (Numbering.vectors (Fintype.equivFin (Symbol p m)) s).apply_symm_apply a

def number {A : Type} [Fintype A] (v : Fin s → A) : ℕ :=
  (Numbering.vectors (Fintype.equivFin A) s v).val

def row (d : Seven.Data p m s) (z : PairSite p m s) : ℕ → ℤ
  | 0 => number (d.F z).1
  | 1 => number (d.F z).2
  | 2 => number (d.G z).1
  | 3 => number (d.G z).2
  | 4 => number (d.D z).1
  | 5 => number (d.D z).2
  | 6 => d.A z
  | _ => d.B z

def lane (p m s : ℕ) := 8*Size.largest p m s+1

def tape (d : Seven.Data p m s) : Store
  | 0 => s
  | u+1 => if h : u/8 < slots p m s then row d (fromIndex ⟨u/8,h⟩) (u%8) else 0

def address (z : PairSite p m s) (j : ℕ) := 8*(siteIndex z).val+j+1

theorem read (d : Seven.Data p m s) (z : PairSite p m s) {j : ℕ} (hj : j < 8) :
    address z j < lane p m s ∧ tape d (address z j) = row d z j := by
  have hs := (siteIndex z).isLt
  rw [address,lane,←slots_eq]
  refine ⟨by omega,?_⟩
  have hi : (8*(siteIndex z).val+j)/8 = (siteIndex z).val := by omega
  have h' : (8*(siteIndex z).val+j)/8 < slots p m s := by omega
  rw [tape,dite_eq_left h',show (⟨_,h'⟩ : Fin (slots p m s))=siteIndex z from Fin.ext hi,site_left,
    show (8*(siteIndex z).val+j)%8=j by omega]

end BOne.GridLemma
