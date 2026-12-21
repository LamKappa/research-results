import Word3.IndexInput

/-! Charge the setup sweep, register preparation, initialization and
all allocations. The only working region outside the fixed registers
and their scratch space is the tape followed by the sparse directory. -/
set_option autoImplicit false
namespace Word3.Trie.Model
open Ram Batch
variable {X : Type} {C : Context X} {B d s N : X → ℕ}
  {K : X → ℕ → ℕ} {V : X → ℕ → ℤ} {mode : Bool} {w : ℕ}

theorem width (h : Setup C B d s N) (w : ℕ) :
    ∃ q, ∀ x, d x + 2^d x + (N x+1)*(C.n x+2)^w ≤ (C.n x+2)^q := by
  have c : Bound C.n (fun x => C.n x+2) := ⟨1,by simp⟩
  exact (h.depth.read.word.add (h.depth.short.pow 2)).add
    ((h.count.word.add (Bound.const _ 1)).mul (c.pow w))

theorem budget (h : Setup C B d s N) :
    ∃ k, ∀ x, price (N x) (d x) ≤ charge (C.n x) (N x) k := by
  have z := (Tiny.const C.n 1928).add ((Tiny.const C.n 1989).mul h.depth.short.tiny)
  obtain ⟨k,hk⟩ := z
  refine ⟨k,fun x => ?_⟩
  apply le_trans _ (Nat.mul_le_mul_left (N x+1) (hk x))
  change 677 + (1251+1989*d x)*N x ≤ (N x+1)*(1928+1989*d x)
  rw [Nat.succ_mul (N x),Nat.mul_comm (N x)]
  rw [Nat.add_comm 677]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

structure Indexed (C : Context X) (B d s N : X → ℕ)
    (F : X → ℕ → ℤ) (x : X) (m u : Store) : Prop where
  table : Present (B x) (d x) (1+N x*d x) (F x) u
  same : Unchanged C s (fun x => span (B x) (N x) (d x)) x m u

theorem execute (h : Setup C B d s N) (a : Data C mode d N K V w)
    {x D m u} (p : Prepared C B d s N K (fun x => payload mode (V x)) x D m u)
    (small : d x + 2^d x + (N x+1)*(C.n x+2)^w ≤ D.limit)
    (hw : D.words ≤ D.limit) :
    Achieves D (build mode) u (price (N x) (d x))
      (Indexed C B d s N (fun x => actual mode (N x) (K x) (V x)) x m) := by
  have h₀ := h.above x
  have h₁ := h.separate x
  have h₂ := h.space p.live
  have hpair := (Nat.le_add_right _ _).trans small
  have hcost : (N x+1)*(C.n x+2)^w ≤ D.limit := (Nat.le_add_left ..).trans small
  have hw' : (C.n x+2)^w ≤ D.limit := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hcost
  have r : Room D (s x) (B x) (d x) (N x) :=
    ⟨h₀,h₁,⟨by omega,h₂,hw⟩,(Nat.le_add_right ..).trans hpair⟩
  have y : Batch.Data D (d x) (N x) (K x) (payload mode (V x)) :=
    ⟨a.keys x,fun i hi => (a.keys x i hi).le.trans ((Nat.le_add_left ..).trans hpair),
      fun i hi => (a.magnitudes x i hi).trans hw'⟩
  have e₀ : u 0 = B x := p.header (Stamp.reg 0 B) (by simp [controls])
  have e₁ : u 6 = N x := p.header (Stamp.reg 6 N) (by simp [controls])
  have e₂ : u 7 = s x := p.header (Stamp.reg 7 s) (by simp [controls])
  have e₃ : u 16 = d x := p.header (Stamp.reg 16 d) (by simp [controls])
  have action : Achieves D (build mode) u (price (N x) (d x))
      fun z => ∃ t, Built (B x) (d x) (s x) (N x) (actual mode (N x) (K x) (V x)) u z t := by
    cases mode
    · exact first r y p.records e₀ e₁ e₂ e₃
    · exact sums r y (a.magnitudes x) ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hcost)
        p.records e₀ e₁ e₂ e₃
  apply action.imp
  rintro z ⟨t,ht⟩
  refine ⟨⟨t,ht.size,ht.valid,ht.data⟩,?_⟩
  intro j hj l upper
  change j < s x ∨ span (B x) (N x) (d x) ≤ j at upper
  apply (ht.keep j (by omega) (by omega)).trans
  apply p.same j hj l
  change j < s x ∨ s x+2*N x ≤ j
  unfold span past edge at upper;omega

end Word3.Trie.Model
