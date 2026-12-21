import Word3.IntegerTable
import Word3.Scalar

/-! A one-block table at one tail frequency. The three dimensions may
be padded to the output rank used for the fixed formula. The extra
space is needed only while this single frequency is active. -/
noncomputable section
namespace Word3.Core
open Transform Contraction
open scoped Classical

def radix (m e k : ℕ) := 2 ^ ((Format.width m e+2)*k)
def compact (m e : ℕ) := 2 ^ (50616*m+3*e)
variable {m e k a b c x y z : ℕ}

theorem inflate (ha : a ≤ 2^x) (hb : b ≤ 2^y) (hc : c ≤ 2^z)
    (hs : x+y+z ≤ 50616*m+3*e) : a*(b*c) ≤ compact m e := by
  have h := Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)
  rw [← pow_add,← pow_add,← Nat.add_assoc] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) hs)

variable {H E W A C B : Type} [Fintype H] [Fintype E] [Fintype W] [Fintype A] [Fintype C] [Fintype B]

theorem sizes (hf : Format.Fits (shape H E W A C B) m e) :
    Fintype.card (H × A × E) ≤ compact m e ∧
    Fintype.card (H × C × W) ≤ compact m e ∧
    Fintype.card (B × E × W) ≤ compact m e := by
  simp only [Fintype.card_prod]
  exact ⟨inflate hf.ac hf.a hf.ab (by omega), inflate hf.ac hf.c hf.cb (by omega),
    inflate hf.b hf.ab hf.cb (by omega)⟩

theorem axis {V : Type} [Fintype V] (h : Fintype.card V ≤ compact m e) (k : ℕ) :
    Nonempty ((Fin k → V) ↪ Fin (radix m e k)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,radix,pow_mul]
  exact Nat.pow_le_pow_left (h.trans
    (Nat.pow_le_pow_right (by decide) (by unfold Format.width; omega))) _

variable {S D : Type} [Fintype S] [Fintype D] [DecidableEq S] [DecidableEq D]
  [DecidableEq H] [DecidableEq E] [DecidableEq W]
  {plus : D → D → D} {merge : S → S → S}

def Realized (K : Kernel D E plus) (L : Kernel S W merge)
    (T : Aux H C A B S D) (m e : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ Z : IntegerTable.Square (Fin k → H × A × E) (Fin k → H × C × W)
    (Fin k → B × E × W) (radix m e k),
    Z.Valid (Table.lift (entry K L T))

theorem realize (prices : Geom.AdmitsPrices ℚ) (K : Kernel D E plus) (L : Kernel S W merge)
    (T : Aux H C A B S D) (hf : Format.Fits (shape H E W A C B) m e) : Realized K L T m e := by
  obtain ⟨k,hk,form⟩ := Decomposition.existence prices ((routing K L T).merge.fits hf)
  obtain ⟨P,hP⟩ := Table.split (T := routing K L T) form
  have he : (routing K L T).entry = entry K L T := by
    funext i j k
    exact route_entry K L T i j k
  rw [he] at hP
  obtain ⟨hA,hC,hB⟩ := sizes hf
  obtain ⟨i⟩ := axis hA k
  obtain ⟨j⟩ := axis hB k
  obtain ⟨l⟩ := axis hC k
  obtain ⟨Z,hZ,_,_,_⟩ := IntegerTable.square hP i l j
  exact ⟨k,hk,Z,hZ⟩

end Word3.Core
