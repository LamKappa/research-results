import RP.SF165.Rate.ExactAngles

/-! A point may occur in many leaves. Verify upper bounds on all opposing
vertices once at each relevant point, then reuse them for every cross test.
A signed pair and predecessor denominator are only a lossless encoding. -/
namespace R65.Rate.Fast
open Cfg
local notation "F" => Fr.ofRat

def frac (x y d : ℕ) : Fr := ⟨x,y,d+1,Nat.succ_pos _⟩

structure Market where
  normal : Bool → Fr
  pair : Bool → Bool → Fr

def splitB {α : Type} (f t : α) : Bool → α := fun b => if b then t else f
def cut5 (a b c d e : Fr) : Cut → Fr
  | .zero => a
  | .half => b
  | .fraction => c
  | .middle => d
  | .one => e

abbrev Critical := Bool → Cut → Fr

def Market.OK (P : Point) (pr : Bool) (M : Market) :=
  (∀ db, norm (F P.s) (F P.f) (F (normalJ db)) ≤ M.normal db) ∧
  ∀ w b, pairMax (F P.s) (F P.f) pr w b ≤ M.pair w b
instance (P : Point) (pr : Bool) (M : Market) : Decidable (M.OK P pr) := by
  unfold Market.OK; infer_instance

def CriticalOK (k : Kind) (P : Point) (h : ℚ) (Z : Critical) :=
  ∀ b : Bool, ∀ j ∈ cuts,
    let sc := k.low || (k == .high && b)
    pureMax k P.s P.f h sc j ≤ Z sc j
instance (k : Kind) (P : Point) (h : ℚ) (Z : Critical) :
    Decidable (CriticalOK k P h Z) := by unfold CriticalOK; infer_instance

structure Limits where
  market : Market
  pureFee : Critical

def Limits.OK (k : Kind) (P : Point) (h : ℚ) (L : Limits) :=
  L.market.OK P k.pr ∧ CriticalOK k P h L.pureFee

def dueMargin (L : Limits) (k : Kind) (h : ℚ) (ignore : Bool) (g : Signal)
    (p : Point) (A : Body) : Bill → Fr
  | .normal db => (if db then H p.s A else S p.s A) - L.market.normal db
  | .critical cut => share p.s (cut.atF p.f) A - L.pureFee (g.eligible k) cut
  | .pair => priceSmall p A - F A.K - L.market.pair false g.sendB
  | .wide => priceWide p A - F A.K - L.market.pair true g.sendB
  | c => margin k h ignore g p A c

theorem cut_mem (j : Cut) : j ∈ cuts := by cases j <;> decide

variable {L M : Limits} {k : Kind} {p q : Point} {h : ℚ} {ignore : Bool}

theorem due_le (hL : L.OK k p h) (g : Signal) (A : Body) (b : Bill) :
    (dueMargin L k h ignore g p A b).val ≤ (margin k h ignore g p A b).val := by
  cases b with
  | normal db =>
    simp only [dueMargin,margin,Fr.val_sub]
    exact sub_le_sub le_rfl ((Fr.le_iff _ _).mp (hL.1.1 db))
  | critical cut =>
    simp only [dueMargin,margin,Fr.val_sub]
    exact sub_le_sub le_rfl ((Fr.le_iff _ _).mp (hL.2 g.notify cut (cut_mem cut)))
  | pair =>
    simp only [dueMargin,margin,Fr.val_sub]
    exact sub_le_sub le_rfl ((Fr.le_iff _ _).mp (hL.1.2 false g.sendB))
  | wide =>
    simp only [dueMargin,margin,Fr.val_sub]
    exact sub_le_sub le_rfl ((Fr.le_iff _ _).mp (hL.1.2 true g.sendB))
  | _ => exact le_rfl

def leB (x y : Fr) : Bool := Nat.ble (x.a*y.d+y.b*x.d) (y.a*x.d+x.b*y.d)
theorem leB_sound {x y : Fr} (h : leB x y = true) : x ≤ y := Nat.le_of_ble_eq_true h

def billsOK (L M : Limits) (k : Kind) (h : ℚ) (ignore miss : Bool)
    (p q : Point) (B E : Bank) (j : Index) :=
  (bills k miss (signal miss j)).all (fun c => leB (2*(-F σ))
    (dueMargin L k h ignore (signal miss j) p (read k E miss j) c +
     dueMargin M k h ignore (signal miss j) q (read k B miss j) c))

def indices : List Index := [0,1,2,3,4,5,6,7,8,9]
theorem all_indices : ∀ j : Index, j ∈ indices := by decide

def couple (L M : Limits) (k : Kind) (h : ℚ) (ignore miss : Bool)
    (p q : Point) (B E : Bank) :=
  indices.all (billsOK L M k h ignore miss p q B E)

theorem couple_sound {B E : Bank} {miss : Bool} (hL : L.OK k p h) (hM : M.OK k q h)
    (hc : couple L M k h ignore miss p q B E = true) :
    CrossOK k (guard k h ignore p) (guard k h ignore q) B E miss := by
  intro j c hmem
  have h₁ := List.all_eq_true.mp hc j (all_indices j)
  have h₂ := leB_sound (List.all_eq_true.mp h₁ c hmem)
  have hu := (Fr.le_iff _ _).mp h₂
  rw [Fr.val_add] at hu
  have he := hu.trans (add_le_add (due_le hL _ _ _) (due_le hM _ _ _))
  simpa only [Fr.val_mul,Fr.val_2,Fr.val_neg,Fr.val_ofRat,margin_ok] using he

def pairChecks (k : Kind) (p : Patch) (L : Three Limits) (c : Cell) (ij : Fin 3 × Fin 3) :=
  let fn := fun miss => couple (L ij.1) (L ij.2) k (minimum p) c.ignore miss
    (p ij.1) (p ij.2) (c.price ij.1) (c.price ij.2)
  fn false && fn true

def localCheck (k : Kind) (p : Patch) (L : Three Limits) (c : Cell) :=
  decide (PatchOK k p c.low ∧ (∀ i, BankOK k (c.price i))) &&
    checks.all (pairChecks k p L c)

theorem local_sound {k : Kind} {p : Patch} {L : Three Limits} {c : Cell}
    (hL : ∀ i, (L i).OK k (p i) (minimum p)) (hb : localCheck k p L c = true) :
    c.OK k p := by
  rw [localCheck,Bool.and_eq_true] at hb
  obtain ⟨a,b⟩ := hb
  obtain ⟨u,v⟩ := of_decide_eq_true a
  refine ⟨u,v,?_⟩
  intro ij hi miss
  have h := List.all_eq_true.mp b ij hi
  simp only [pairChecks,Bool.and_eq_true] at h
  cases miss
  · exact couple_sound (hL ij.1) (hL ij.2) h.1
  · exact couple_sound (hL ij.1) (hL ij.2) h.2

end R65.Rate.Fast
