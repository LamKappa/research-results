import RP.Tempo.Slice
namespace Tempo.Bin
open Cell
/-- Each actual body evaluation can be located by its suffix. -/
def handle (p : Program) (x u v : Word) := (p.run .limbs (ask x u v)).1

structure Paid (p : Program) (x b : Word) (l : List Word) (n : ℕ) : Prop where
  sizes : ∀ t, t <:+ l → Scale.limbs.size (t.foldr (handle p x) b) ≤ n
  calls : ∀ a t, a::t <:+ l →
    (p.run .limbs (ask x a (t.foldr (handle p x) b))).2 ≤ n

theorem Paid.base (p : Program) (x b : Word) {n : ℕ} (h : Scale.limbs.size b ≤ n) :
    Paid p x b [] n := by
  constructor
  · intro t ht
    rw [List.suffix_nil.mp ht]
    exact h
  intro a t ht
  have := ht.length_le
  simp at this

theorem Paid.more {p : Program} {x a b : Word} {l : List Word} {n k : ℕ}
    (h : Paid p x b l n) (hn : n ≤ k)
    (happ : (p.run .limbs (ask x a (l.foldr (handle p x) b))).2 ≤ k) :
    Paid p x b (a::l) k := by
  constructor
  · intro t ht
    rcases rear ht with rfl|ht
    · exact (p.delivers ..).trans happ
    exact (h.sizes t ht).trans hn
  intro c t ht
  rcases rear ht with ht|ht
  · obtain ⟨rfl,rfl⟩ := List.cons.inj ht
    exact happ
  exact (h.calls _ _ ht).trans hn

theorem unwound (p : Program) (x b : Word) (w : Word) (n : ℕ) :
    let z := walkAux .limbs (p.run .limbs) x b n w
    z.1=(chunks n w).foldr (handle p x) b ∧ Paid p x b (chunks n w) z.2 := by
  induction n generalizing w with
  | zero =>
    exact ⟨rfl,Paid.base p x b
      ((Scale.output .limbs _ b).trans (Nat.zero_add _).ge)⟩
  | succ n ih =>
    rw [walkAux,chunks]
    by_cases e : w=[]
    · simp only [ite_eq_left e,pay]
      exact ⟨rfl,Paid.base p x b
        ((Scale.output .limbs _ b).trans (Nat.zero_add _).ge)⟩
    obtain ⟨he,hp⟩ := ih (rest w)
    simp only [ite_eq_right e,pay,he]
    exact ⟨rfl,hp.more (by omega) (by omega)⟩

end Tempo.Bin
