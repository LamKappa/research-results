import DD.Tile.Page
/-! Interfaces for the branch gauges. The sign convention throughout is
nonnegative. An alternative with two entries has a conjunctive meaning. -/
namespace DD.Tile
namespace Page
open Term

variable {x : ℕ → ℝ} {a b c d k v t : Term}

theorem two_live {a b : Pair} :
    (either [a,b]).Live x ↔
    (0 ≤ a.1.eval x ∧ 0 ≤ a.2.eval x) ∨ (0 ≤ b.1.eval x ∧ 0 ≤ b.2.eval x) := by
  rw [either_live]
  constructor
  · rintro ⟨i,hi,_,p⟩
    rcases (show i=0 ∨ i=1 by have n : i < 2 := hi; omega) with rfl|rfl
    · exact Or.inl p
    · exact Or.inr p
  · rintro (p|p)
    · exact ⟨0,by simp,by decide,p⟩
    · exact ⟨1,by simp,by decide,p⟩

theorem three_live {a b c : Pair} :
    (either [a,b,c]).Live x ↔
    (0 ≤ a.1.eval x ∧ 0 ≤ a.2.eval x) ∨ (0 ≤ b.1.eval x ∧ 0 ≤ b.2.eval x) ∨
    (0 ≤ c.1.eval x ∧ 0 ≤ c.2.eval x) := by
  rw [either_live]
  constructor
  · rintro ⟨i,hi,_,p⟩
    have n : i < 3 := hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact Or.inl p
    · exact Or.inr (Or.inl p)
    · exact Or.inr (Or.inr p)
  · rintro (p|p|p)
    · exact ⟨0,by simp,by decide,p⟩
    · exact ⟨1,by simp,by decide,p⟩
    · exact ⟨2,by simp,by decide,p⟩

theorem four_live :
    (either [one a,one b,one c,one d]).Live x ↔
    0 ≤ a.eval x ∨ 0 ≤ b.eval x ∨ 0 ≤ c.eval x ∨ 0 ≤ d.eval x := by
  rw [either_live]
  constructor
  · rintro ⟨i,_,hi,p⟩
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · exact Or.inl p.1
    · exact Or.inr (Or.inl p.1)
    · exact Or.inr (Or.inr (Or.inl p.1))
    · exact Or.inr (Or.inr (Or.inr p.1))
  · rintro (p|p|p|p)
    · exact ⟨0,by simp,by decide,p,le_refl _⟩
    · exact ⟨1,by simp,by decide,p,le_refl _⟩
    · exact ⟨2,by simp,by decide,p,le_refl _⟩
    · exact ⟨3,by simp,by decide,p,le_refl _⟩

@[simp] theorem two_simple :
    (either (two a b)).Live x ↔ 0 ≤ a.eval x ∨ 0 ≤ b.eval x := by
  rw [two,two_live];simp [one]

theorem three_simple :
    (either [one a,one b,one c]).Live x ↔ 0 ≤ a.eval x ∨ 0 ≤ b.eval x ∨ 0 ≤ c.eval x := by
  rw [three_live];simp [one]

def both (a : Term) : Page := facts [a,-a]
def higher (v a b : Term) : Page := facts [v-a,v-b] ++ either (two (a-v) (b-v))
def lowerOf (v a b : Term) : Page := higher (-v) (-a) (-b)
def cap (v a b k : Term) : Page := higher v a b ++ facts [k-v]
def put (t : Bool) (p : Page) : Page := if t then p else clear
def all (l : List Page) := l.foldr join clear

@[simp] theorem both_live : (both a).Live x ↔ a.eval x = 0 := by
  simp only [both,facts_live,List.forall_mem_cons,List.not_mem_nil,false_implies,
    Term.ev_neg]
  constructor
  · rintro ⟨h,k,_⟩;linarith
  · intro h;simp [h]

@[simp] theorem higher_live : (higher v a b).Live x ↔
    v.eval x = max (a.eval x) (b.eval x) := by
  simp only [higher,join_live,two_simple,facts_live,List.forall_mem_cons,
    List.not_mem_nil,false_implies,ev_sub]
  constructor
  · rintro ⟨⟨h₁,h₂,_⟩,q⟩
    refine le_antisymm ?_ (max_le (by linarith) (by linarith))
    rcases q with q|q
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  · intro h;rw [h];rcases le_total (a.eval x) (b.eval x) with e|e
    · simp [e]
    · simp [e]

@[simp] theorem lower_live : (lowerOf v a b).Live x ↔
    v.eval x = min (a.eval x) (b.eval x) := by
  rw [lowerOf,higher_live,ev_neg,ev_neg,ev_neg]
  rcases le_total (a.eval x) (b.eval x) with e|e
  · rw [min_eq_left e,max_eq_left (neg_le_neg e),neg_inj]
  · rw [min_eq_right e,max_eq_right (neg_le_neg e),neg_inj]

@[simp] theorem cap_live : (cap v a b k).Live x ↔
    v.eval x = max (a.eval x) (b.eval x) ∧ v.eval x ≤ k.eval x := by
  simp [cap,sub_nonneg]

@[simp] theorem put_live {u : Bool} {p : Page} : (put u p).Live x ↔ (u → p.Live x) := by
  cases u <;> simp [put]

theorem all_live {l : List Page} : (all l).Live x ↔ ∀ p ∈ l, p.Live x := by
  induction l with
  | nil => exact iff_of_true clear_live (by simp)
  | cons a l ih =>
    change Live x (a ++ all l) ↔ _
    rw [join_live,ih,List.forall_mem_cons]
end Page
end DD.Tile
