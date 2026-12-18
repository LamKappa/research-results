import RP.SF85.DeskDivide
namespace R85.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [QCode V] [QCode E] [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E}

variable {t₀ : Table g N p L} {m₀ u₀ : V → V → ℚ} {f₀ : V → V → Claim V E}
  {w₀ : List (V × V)} {τ : List V}


abbrev Offers (V E : Type) := Finset (Finset E × Finset V)
structure Printed (V E : Type) where
  toll : V → V → ℚ
  file : Sheet V E
  quotes : Offers V E

variable {d₀ d₁ : Printed V E}

def check (g : Net V E D) (N : Finset E) (p : V → ℚ)
    (m : V → V → ℚ) (f : Sheet V E) : Printed V E :=
  let prices := buffer univ.serial m
  let items := buffer univ.serial (save g f)
  ⟨fetch 0 prices,fetch (nil V E) items,bids g N p f⟩

def capCount (V : Type) [Fintype V] := Fintype.card V * Fintype.card V * Fintype.card V

structure Sound (g : Net V E D) (N : Finset E) (p : V → ℚ) (e : Offers V E) : Prop where
  small : e.card ≤ capCount V
  backed : ∀ F S, (F,S) ∈ e → g.Gain N p F S

def Tagged (t : Table g N p L) (d : Printed V E) :=
  t.toll = d.toll ∧ Backed t d.file

structure Done (g : Net V E D) (N : Finset E) (p : V → ℚ) (k : ℕ) (L : Finset V)
    (d : Printed V E) : Prop where
  honest : Sound g N p d.quotes
  certified : d.quotes=∅ → ∃ n ≤ L.card, ∃ t : Table g N p L, Tagged t d ∧
    Tables g N p k L n t ∧ t.Covers

theorem check_sound (hs : Supports g N p L m₀ f₀) :
    Sound g N p (check g N p m₀ f₀).quotes :=
  ⟨bid_bound _ _ _ _,fun _ _ h => hs.sound h⟩

theorem check_tag (hp : ∀ v, 0 ≤ p v) (hs : Supports g N p L m₀ f₀)
    (he : (check g N p m₀ f₀).quotes = ∅) :
    ∃ t : Table g N p L, Tagged t (check g N p m₀ f₀) ∧ t.toll=m₀ := by
  obtain ⟨t,h1,h2⟩ := hs.record hp he
  exact ⟨t,by simp only [Tagged,check,fetch_buffer (vs:=univ.serial) (by simp)];exact ⟨h1,h2⟩,h1⟩

def initial (g : Net V E D) (N : Finset E) (p : V → ℚ) :=
  let paths := allPaths g N (baseCost g N)
  let routes := readPath g N (baseCost g N) paths
  check g N p (fun x y => (routes x y).fee) (originals g N routes)

theorem initial_ok (g : Net V E D) (N : Finset E) (hp : ∀ v, 0 ≤ p v) (k : ℕ) :
    Done g N p k ∅ (initial g N p) := by
  have hs := supports_origin g N p
  refine ⟨check_sound hs,?_⟩
  intro he
  obtain ⟨t,ha,ht⟩ := check_tag hp hs he
  refine ⟨0,Nat.zero_le _,t,ha,.base ht,?_⟩
  obtain ⟨d,h1,h2⟩ := start_table g N p
  intro x y A c hs hw
  rw [ht,← h2]
  exact h1 _ _ _ _ hs hw

def brief (g : Net V E D) (N : Finset E) (p : V → ℚ) (L H : Finset V) (k : ℕ)
    (d : Printed V E) :=
  check g N p (draftPrices g N p L H d.toll (2*(3*k)+1))
    (draft g N p L H d.toll d.file (2*(3*k)+1))

def finalPrice (g : Net V E D) (N : Finset E) (p : V → ℚ) (L : Finset V)
    (m : V → V → ℚ) (x y : V) :=
  min (m x y) (routeCost g N (arcAt m p L) x y)

def extend (g : Net V E D) (N : Finset E) (p : V → ℚ) (L : Finset V)
    (d : Printed V E) :=
  let paths := allPaths g N (arcAt d.toll p L)
  let routes := readPath g N (arcAt d.toll p L) paths
  check g N p (fun x y => min (d.toll x y) (routes x y).fee) (recover g p d.toll d.file routes)

def push (g : Net V E D) (N : Finset E) (p : V → ℚ) (L H : Finset V) (k : ℕ)
    (d : Printed V E) :=
  if d.quotes=∅ then
    let u := brief g N p L H k d
    if u.quotes=∅ then extend g N p (L ∪ H) u else u
  else d
end Desk
end
end R85.Net.Band

