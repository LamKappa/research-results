import DD.Tile.Form
namespace DD.Tile

abbrev Pair := Term × Term
abbrev Choice := List Pair

def one (v : Term) : Pair := (v,0)
def two (x y : Term) : Choice := [one x, one y]
def defaultChoice : Choice := [one 0]

structure Page where
  base : List Term := []
  choices : List Choice := []
deriving Inhabited

namespace Page

def clear : Page := {}
def facts (l : List Term) : Page := {base := l}
def either (l : Choice) : Page := {choices := [l]}
def join (a b : Page) : Page := ⟨a.base ++ b.base, a.choices ++ b.choices⟩
instance : Append Page := ⟨join⟩

def entry {α : Type} (d : α) (a : List α) (n : ℕ) : α := (a[n]?).getD d
def clause (p : Page) (i : ℕ) := entry defaultChoice p.choices i
def leaf (p : Page) (i k : ℕ) : Pair := entry (one 0) (p.clause i) k
def cell (i k : ℕ) := 128 + 8*i + 2*k
def bank (p : Page) (j : ℕ) : Term :=
  if j < 128 then entry 0 p.base j else
  let d := j-128
  let g := p.leaf (d/8) (d/2%4)
  if d%2 = 0 then g.1 else g.2

def convert (p : Page) (t : Term) : Sheet where
  row := fun j => (p.bank j).form.data
  head := t.form.data
  initial := 2^128 - 1
  count := fun j => (p.clause j).length
  mark := fun j k => 3 <<< (cell j k)

def Makes (x : ℕ → ℝ) (c : Choice) :=
  ∃ k < c.length, k < 4 ∧
      0 ≤ (entry (one 0) c k).1.eval x ∧ 0 ≤ (entry (one 0) c k).2.eval x

def Live (x : ℕ → ℝ) (p : Page) :=
  (∀ f ∈ p.base, 0 ≤ f.eval x) ∧ (∀ a ∈ p.choices, Makes x a)

variable {x : ℕ → ℝ} {p q : Page} {t : Term}

theorem default_good (x : ℕ → ℝ) : Makes x defaultChoice := by
  exact ⟨0,by decide,by decide,le_refl _,le_refl _⟩

@[simp] theorem join_live : (p ++ q).Live x ↔ p.Live x ∧ q.Live x := by
  change Live x (join p q) ↔ _
  simp only [Live,join,List.forall_mem_append]
  exact and_and_and_comm

@[simp] theorem clear_live : clear.Live x := by simp [Live,clear]
@[simp] theorem facts_live {l : List Term} : (facts l).Live x ↔ ∀ t ∈ l, 0 ≤ t.eval x :=
  by simp [Live,facts]
@[simp] theorem either_live {c : Choice} : (either c).Live x ↔ Makes x c :=
  by simp [Live,either]

theorem entry_ok {α : Type} {d : α} {f : α → Prop} {l : List α}
    (z : f d) (hf : ∀ a ∈ l, f a) (i : ℕ) : f (entry d l i) := by
  by_cases h : i < l.length
  · simpa only [entry,List.getElem?_eq_getElem h,Option.getD_some] using
      hf _ (List.getElem_mem h)
  · simpa only [entry,List.getElem?_eq_none (le_of_not_gt h),Option.getD_none] using z

theorem bank_first (p : Page) {j k : ℕ} (hk : k < 4) :
    p.bank (cell j k) = (p.leaf j k).1 ∧
    p.bank (cell j k + 1) = (p.leaf j k).2 := by
  unfold bank cell
  simp only [ite_eq_right (show ¬128 + 8*j + 2*k < 128 by omega),
    ite_eq_right (show ¬128 + 8*j + 2*k + 1 < 128 by omega),
    show (128 + 8*j + 2*k - 128)/8 = j by omega,
    show (128 + 8*j + 2*k + 1 - 128)/8 = j by omega,
    show (128 + 8*j + 2*k - 128)/2%4 = k by omega,
    show (128 + 8*j + 2*k + 1 - 128)/2%4 = k by omega,
    ite_eq_left (show (128 + 8*j + 2*k - 128)%2 = 0 by omega),
    ite_eq_right (show ¬(128 + 8*j + 2*k + 1 - 128)%2 = 0 by omega), and_self]

theorem Live.fits (h : p.Live x) (hx : Orthant x) (z : Term) :
    (p.convert z).Fits x ((z.form.factor:ℝ)*z.eval x) := by
  refine ⟨hx,(z.safe x).data,?_,?_⟩
  · intro i hi
    change (2^128-1:ℕ).testBit i = true at hi
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hi
    apply Term.grant
    rw [bank,ite_eq_left hi]
    exact entry_ok (f := fun a : Term => 0 ≤ a.eval x) (by simp) h.1 _
  · intro j
    have hc : Makes x (p.clause j) := entry_ok (default_good x) h.2 j
    obtain ⟨k,hk,lim,u,v⟩ := hc
    refine ⟨k,hk,?_⟩
    intro i hi
    apply Term.grant
    change ((3:ℕ) <<< cell j k).testBit i = true at hi
    rw [Nat.testBit_shiftLeft,show (3:ℕ) = 2^2-1 by decide,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hi
    rcases (show i = cell j k ∨ i = cell j k + 1 by omega) with rfl|rfl
    · rw [(p.bank_first lim).1];exact u
    · rw [(p.bank_first lim).2];exact v

def Sealed (p : Page) (f : Term) := 0 < f.form.factor ∧ Submitted (p.convert f)
theorem Sealed.nonneg (ok : p.Sealed t) (live : p.Live x) (hx : Orthant x) :
    0 ≤ t.eval x := nonneg_of_mul_nonneg_right (ok.2.sound (live.fits hx _))
      (by exact_mod_cast ok.1)
end Page
end DD.Tile
