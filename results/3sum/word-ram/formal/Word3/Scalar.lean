import Word3.Rectangles
import Word3.Contraction
import Mathlib.Data.Fintype.EquivFin

/-! At one tail frequency the ordinary transformed array and the Walsh
array meet on three shared labels. Values at incompatible names vanish.
C.1's row and column offsets can all be handled in the auxiliary table. -/
noncomputable section
namespace Word3.Contraction
open Transform Format

variable {H E W A C B : Type} [Fintype H] [Fintype E] [Fintype W] [Fintype A] [Fintype C] [Fintype B]

abbrev shape (H E W A C B : Type) [Fintype H] [Fintype E] [Fintype W]
    [Fintype A] [Fintype C] [Fintype B] : Size :=
  ⟨Fintype.card H, Fintype.card E, Fintype.card W, Fintype.card A, Fintype.card C, Fintype.card B⟩

abbrev code {I : Type} [Fintype I] := Fintype.equivFin I

abbrev Name (H E W A C B : Type) [Fintype H] [Fintype E] [Fintype W]
    [Fintype A] [Fintype C] [Fintype B] := Index (shape H E W A C B)

def tag (h : H) (e : E) (w : W) (a : A) (o : C) (b : B) : Name H E W A C B :=
  (((((code h, code e), code w), code a), code o), code b)

variable {S D : Type} [Fintype S] [Fintype D] [DecidableEq S] [DecidableEq D]
  {plus : D → D → D} {merge : S → S → S}

def auxTable (K : Kernel D E plus) (L : Kernel S W merge) (T : Aux H C A B S D)
    (i : Name H E W A C B) :=
  scalar K L (T (code.symm (AC i)) (code.symm (CC i)) (code.symm (AA i)) (code.symm (BB i)))
    (code.symm (CB i)) (code.symm (AB i))

def routing (K : Kernel D E plus) (L : Kernel S W merge) (T : Aux H C A B S D) :
    Table.Factors ℚ (H × A × E) (H × C × W) (B × E × W) (shape H E W A C B) where
  left x h e a := if h = code x.1 ∧ e = code x.2.2 ∧ a = code x.2.1 then 1 else 0
  out y h w o := if h = code y.1 ∧ w = code y.2.2 ∧ o = code y.2.1 then 1 else 0
  right z e w b := if e = code z.2.1 ∧ w = code z.2.2 ∧ b = code z.1 then 1 else 0
  coeff := auxTable K L T

theorem route_entry [DecidableEq H] [DecidableEq E] [DecidableEq W]
    (K : Kernel D E plus) (L : Kernel S W merge) (T : Aux H C A B S D)
    (x : H × A × E) (y : H × C × W) (z : B × E × W) :
    (routing K L T).entry x y z = entry K L T x y z := by
  unfold Table.Factors.entry
  rw [Fintype.sum_eq_single (tag x.1 x.2.2 y.2.2 x.2.1 y.2.1 z.1)]
  · simp only [routing, AC, AB, CB, AA, CC, BB, tag, auxTable, Equiv.symm_apply_apply,
      Equiv.apply_eq_iff_eq, entry]
    split_ifs <;> simp_all
  · intro i hi
    rcases i with ⟨⟨⟨⟨⟨u,v⟩,w⟩,a⟩,o⟩,b⟩
    simp only [routing, AC, AB, CB, AA, CC, BB]
    split_ifs <;> try simp
    rename_i hx hy hz
    obtain ⟨rfl,rfl,rfl⟩ := hx
    obtain ⟨_,rfl,rfl⟩ := hy
    obtain ⟨_,_,rfl⟩ := hz
    exact (hi rfl).elim

end Word3.Contraction
