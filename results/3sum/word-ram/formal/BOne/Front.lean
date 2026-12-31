import BOne.Menu

/-! The population of front tests. W is the set of (shift, word, j),
V the views tagged by the shift. B includes the reverse view and j.
The omitted colour digits are the only extra information needed when
the two sites coincide. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne
open Finset Word3.Rank

structure Front (V W B Z : Type) (p n : ℕ) where
  site : V → Z
  valid : V → Prop
  need : V → Dig p n
  read : W → V
  post : W → Z
  ask : W → Dig p n
  code : W → B
  determine : ∀ w w', code w = code w' → post w = post w'
  inject : ∀ w w', valid (read w) → valid (read w') → code w = code w' →
    site (read w) = site (read w') → need (read w) = need (read w') → w = w'

namespace Front
variable {V W B Z M : Type} {p n : ℕ}
  (D : Front V W B Z p n) (f : M → Z → ZMod p)
  (r : Fin n → M)

def matchesTo (t : ℕ) (z : Z) (a : Dig p n) :=
  ∀ i : Fin n, i.val < t → f (r i) z = a i

theorem next (i : Fin n) (m : M) (z : Z) (a : Dig p n) :
    matchesTo f (Function.update r i m) (i.val+1) z a ↔
      matchesTo f r i.val z a ∧ f m z = a i := by
  constructor
  · intro h
    exact ⟨fun j hj => by
      have q := h j (by omega)
      rwa [Function.update_of_ne (by intro he;subst j;omega : j ≠ i)] at q,
      by simpa using h i (Nat.lt_succ_self _)⟩
  · rintro ⟨h,t⟩ j hj
    by_cases he : j = i
    · simpa [he] using t
    · rw [Function.update_of_ne he]; exact h _ (by omega)

variable [Fintype V] [Fintype W]

def kept (t : ℕ) : Finset V :=
  univ.filter fun v => D.valid v ∧ matchesTo f r t (D.site v) (D.need v)

def supply (t : ℕ) : Finset W :=
  univ.filter fun w => D.read w ∈ D.kept f r t ∧ matchesTo f r t (D.post w) (D.ask w)

def localSet (t : ℕ) := (D.supply f r t).filter fun w => D.site (D.read w) = D.post w

omit [Fintype W] in
theorem kept_iff (v : V) (t : ℕ) :
    v ∈ D.kept f r t ↔ D.valid v ∧ matchesTo f r t (D.site v) (D.need v) := by
  simp only [kept,mem_filter,mem_univ,true_and]

theorem supply_iff (w : W) (t : ℕ) :
    w ∈ D.supply f r t ↔ D.read w ∈ D.kept f r t ∧ matchesTo f r t (D.post w) (D.ask w) := by
  simp only [supply,mem_filter,mem_univ,true_and]

omit [Fintype W] in
theorem kept_next (i : Fin n) (m : M) (v : V) :
    v ∈ D.kept f (Function.update r i m) (i.val+1) ↔
      v ∈ D.kept f r i.val ∧ f m (D.site v) = D.need v i := by
  rw [kept_iff,next,kept_iff,and_assoc]

theorem supply_next (i : Fin n) (m : M) (w : W) :
    w ∈ D.supply f (Function.update r i m) (i.val+1) ↔
      w ∈ D.supply f r i.val ∧
      f m (D.site (D.read w)) = D.need (D.read w) i ∧ f m (D.post w) = D.ask w i := by
  rw [supply_iff,kept_next,next,supply_iff]
  tauto

def suffix (t : ℕ) (u : Dig p n) : Dig p (n-t) :=
  fun j => u ⟨t+j.val,by omega⟩

theorem from_suffix {t : ℕ} {x y : Dig p n} {z : Z}
    (hx : matchesTo f r t z x) (hy : matchesTo f r t z y)
    (h : suffix t x = suffix t y) : x = y := by
  funext i
  by_cases hi : i.val < t
  · exact (hx i hi).symm.trans (hy i hi)
  · let j : Fin (n-t) := ⟨i.val-t,by omega⟩
    have he : (⟨t+j.val,by omega⟩ : Fin n) = i := by ext;dsimp [j];omega
    have ht := congrFun h j
    unfold suffix at ht
    rwa [he] at ht

variable [Fintype B] [Fact p.Prime]

theorem same_bound (t : ℕ) : (D.localSet f r t).card ≤ Fintype.card B * p^(n-t) := by
  let compress (w : ↥(D.localSet f r t)) : B × Dig p (n-t) :=
    (D.code w.val,suffix t (D.need (D.read w.val)))
  have inj : Function.Injective compress := by
    rintro ⟨w,hw⟩ ⟨v,hv⟩ eq
    obtain ⟨hc,hs⟩ := Prod.mk.inj eq
    obtain ⟨h1,e1⟩ := mem_filter.mp hw
    obtain ⟨h2,e2⟩ := mem_filter.mp hv
    obtain ⟨ha,a⟩ := (D.kept_iff f r _ _).mp ((D.supply_iff f r _ _).mp h1).1
    obtain ⟨hb,b⟩ := (D.kept_iff f r _ _).mp ((D.supply_iff f r _ _).mp h2).1
    have he := e1.trans ((D.determine _ _ hc).trans e2.symm)
    rw [←he] at b
    exact Subtype.ext (D.inject w v ha hb hc he (from_suffix f r a b hs))
  have h := Fintype.card_le_of_injective compress inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
  exact h

end Front
end BOne
