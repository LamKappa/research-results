import Word3.Stamp
import Word3.ReadIndex

/-! Physical records occupy two consecutive words each. Their local
calculation may use the actual input tape and immutable live arrays. -/
set_option autoImplicit false
namespace Word3.Ram.Pairs

variable {X : Type} {C : Context X} {N s : X → ℕ} {K : X → ℕ → ℕ} {V : X → ℕ → ℤ}

def list (K : X → ℕ → ℕ) (V : X → ℕ → ℤ) (N : X → ℕ) (x : X)
    (i : Fin (2*N x)) : ℤ :=
  if i.val%2=0 then K x (i.val/2) else V x (i.val/2)

def Local (C : Context X) (N : X → ℕ) (K : X → ℕ → ℕ) (V : X → ℕ → ℤ) : Prop :=
  ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : Y → ℕ, NatFast E j → (∀ y, j y < N (π y)) →
      NatFast E (fun y => K (π y) (j y)) ∧ Fast E (fun y => V (π y) (j y))

theorem packed (h : Local C N K V) :
    Fill.Local C (fun x => 2*N x) (list K V N) := by
  intro Y E π em j hj
  have w := h em _ (hj.div (NatFast.const E 2)) (by intro y;have : (j y).val < 2*N (π y) := (j y).isLt;omega)
  have p := (hj.mod (NatFast.const E 2) (by intro;decide)).eq (NatFast.const E 0)
  exact Fast.ite (P:=fun y => (j y).val%2=0) p w.1 w.2

theorem decode {m : Store} {x : X}
    (h : Fill.Installed m (s x) (list K V N x)) : Trie.Batch.Installed m (s x) (N x) (K x) (V x) := by
  intro i hi
  have a := h ⟨2*i,by omega⟩
  have b := h ⟨2*i+1,by omega⟩
  dsimp only [list] at a b
  rw [ite_eq_left (by omega : 2*i%2=0),show 2*i/2=i by omega] at a
  rw [ite_eq_right (by omega : ¬(2*i+1)%2=0),show (2*i+1)/2=i by omega,←Nat.add_assoc] at b
  exact ⟨a,b⟩

theorem write (free : Fill.Free C s (fun x => 2*N x))
    (hs : NatFast C s) (hn : NatFast C N) (h : Local C N K V) :
    Does C (fun x => 2*N x)
      (fun x D m y => C.ready x D y ∧ Fill.Frame C s (fun x => 2*N x) x m y ∧
        Trie.Batch.Installed y (s x) (N x) (K x) (V x)) := by
  have h₀ := Fill.start (f:=list K V N) free hs ((NatFast.const C 2).mul hn) (packed h)
  exact h₀.imp (fun _ p => ⟨p.1,p.2.1,decode (s:=s) p.2.2⟩)

end Word3.Ram.Pairs
