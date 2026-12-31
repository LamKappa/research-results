import RP.SF165.Rate.ExactMixed
import RP.SF165.Rate.Check

namespace R65.Rate.Fast
open Cfg
local notation "F" => Fr.ofRat

def earlyBase (g : Signal) (p : Point) (A : Body) : Col → Fr
  | .single => (F r-F p.s)*F A.v-F g.hazard-F A.D
  | .via => F w-F p.s*F A.v-F A.D
  | .other => F w-F p.s*F A.v+2*(F o-F t)-F A.D
  | .wide => F w+F C-F p.s*F A.v-F A.D

def earlyFlex (g : Signal) (p : Point) (A : Body) (b : Branch) (c : Col) :=
  let l := A.time b
  earlyBase g p A c + (F g.allow-F l.alt)*F (flexibleOffer p.s b.mode c) +
    F l.alt*(F p.s-F R*F p.f) + F l.st*F (earlyG p.s p.f b.second c) +
    F l.on*F (earlyA p.f c) + F l.lift*F (earlyU p.f c)

def S (s : ℚ) (A : Body) := F s-1+(F r-F s)*F A.v-F A.K
def H (s : ℚ) (A : Body) := F w+F s-F s*F A.v-F A.K
def share (s q : ℚ) (A : Body) := S s A + F q*(F C-F r*F A.v)
def priceSmall (p : Point) (A : Body) :=
  F w+F r*(F A.v-F A.vt)/3+F r*F A.vt-F r*F p.f*F A.vt-F p.s*F A.v
def priceWide (p : Point) (A : Body) := F w+F C-F p.s*F A.v-F r*F p.f*F A.vt
def priceThree (p : Point) (A : Body) := F w+F C+F r*F A.v/3-F p.s*F A.v

def margin (k : Kind) (h : ℚ) (ignore : Bool) (g : Signal) (p : Point)
    (A : Body) : Bill → Fr
  | .ordinary c => earlyBase g p A c + F g.allow*F (ordinaryOffer (guard k h ignore p) c)
  | .early b c => earlyFlex g p A b c
  | .receive real => F r*F A.v-F (A.plan real).D
  | .notify => F r*F A.v+F (A.plan true).x-F (A.plan true).c-F doc-F ex
  | .lastOne => S p.s A-F a+F p.f*F (A.plan true).c-(F p.s-1)*F (A.plan true).x
  | .lastTwo real => H p.s A-F a+F p.f*F (A.plan real).c-(F p.s-2)*F (A.plan real).x+
      F (A.plan real).y
  | .normal db => (if db then H p.s A else S p.s A) - norm (F p.s) (F p.f) (F (normalJ db))
  | .critical cut => share p.s (cut.atF p.f) A - pureMax k p.s p.f h (g.eligible k) cut
  | .pair => priceSmall p A - F A.K - pairMax (F p.s) (F p.f) k.pr false g.sendB
  | .wide => priceWide p A - F A.K - pairMax (F p.s) (F p.f) k.pr true g.sendB
  | .three => priceThree p A - F A.K - F (tripleCost p.s)
  | .unkPair => priceSmall p A - F A.N + 1-F g.hazard + (if g.send then F ex else -F doc)
  | .ut0 => priceWide p A - F A.N + 1-F Q
  | .ut1 => priceWide p A - F A.N + 1-F Q-F doc-F K*F p.f + F (guard k h ignore p).relief
  | .ut2 => priceWide p A - F A.N + F (guard k h ignore p).relief -
      (if g.send then 0 else F doc+F K*F p.f)
  | .unkThree => priceThree p A - F A.N + 1-F Q-F doc-2*F K/3
  | .large width owners four => F w+(F width-2)*F C-F p.s*F A.v +
      (if four then F r*F A.v/3 else 0) - F A.K - F owners*F K - F (extraCost p.s)
  | .unkLarge width owners => F w+(F width-2)*F C-F p.s*F A.v - F A.N - (F owners-1)*F K-F doc

@[simp] theorem earlyBase_ok (g : Signal) (P : Board) (A : Body) (c : Col) :
    (earlyBase g P.toPoint A c).val = Rate.earlyBase g P A c := by
  cases c <;> simp [earlyBase,Rate.earlyBase]

theorem earlyFlex_ok (g : Signal) (P : Board) (A : Body) (b : Branch) (c : Col) :
    (earlyFlex g P.toPoint A b c).val = Rate.earlyFlex g P A b c := by
  simp [earlyFlex,Rate.earlyFlex]

set_option maxHeartbeats 1200000 in
theorem margin_ok (k : Kind) (h : ℚ) (ignore : Bool) (g : Signal) (p : Point)
    (A : Body) (b : Bill) :
    (margin k h ignore g p A b).val = Rate.margin k g (guard k h ignore p) A b := by
  cases b with
  | ordinary c =>
    simp only [margin,Rate.margin,Fr.val_add,Fr.val_mul,Fr.val_ofRat]
    rw [← earlyBase_ok]
    rfl
  | early br c => exact earlyFlex_ok g (guard k h ignore p) A br c
  | _ =>
    simp [margin,Rate.margin,S,H,share,priceSmall,priceWide,priceThree,
      Rate.S,Rate.H,Rate.share,Rate.priceSmall,Rate.priceWide,Rate.priceThree,guard]

def Cross (k : Kind) (h : ℚ) (ignore : Bool) (p q : Point) (B E : Bank) (miss : Bool) :=
  ∀ j : Index, ∀ c ∈ bills k miss (signal miss j),
    2*(-F σ) ≤ margin k h ignore (signal miss j) p (read k E miss j) c +
      margin k h ignore (signal miss j) q (read k B miss j) c
instance (k : Kind) (h : ℚ) (ignore : Bool) (p q : Point) (B E : Bank) (miss : Bool) :
    Decidable (Cross k h ignore p q B E miss) := by unfold Cross; infer_instance

theorem cross_sound {k : Kind} {h : ℚ} {ignore : Bool} {p q : Point} {B E : Bank} {miss : Bool}
    (hc : Cross k h ignore p q B E miss) :
    CrossOK k (guard k h ignore p) (guard k h ignore q) B E miss := by
  intro j c hmem
  have he := (Fr.le_iff _ _).mp (hc j c hmem)
  simpa only [Fr.val_mul,Fr.val_2,Fr.val_neg,Fr.val_ofRat,Fr.val_add,margin_ok] using he

def All (k : Kind) (p : Patch) (c : Cell) :=
  ∀ ij ∈ checks, ∀ miss, Cross k (minimum p) c.ignore (p ij.1) (p ij.2)
    (c.price ij.1) (c.price ij.2) miss
instance (k : Kind) (p : Patch) (c : Cell) : Decidable (All k p c) := by unfold All; infer_instance

def check (k : Kind) (p : Patch) (c : Cell) := decide
    (PatchOK k p c.low ∧ (∀ i, BankOK k (c.price i)) ∧ All k p c)

theorem sound {k : Kind} {p : Patch} {c : Cell} (h : check k p c = true) : c.OK k p := by
  obtain ⟨a,b,d⟩ := of_decide_eq_true h
  exact ⟨a,b,fun ij hi miss => cross_sound (d ij hi miss)⟩

end R65.Rate.Fast
