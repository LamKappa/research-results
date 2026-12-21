import Word3.LinkCompile

/-! Three physical row registers, in the contexts in which their
contents are defined. A context extension adds no read-only side data. -/
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Ram
open scoped Classical

variable {X Y : Type} {C : Context X} {E : Context Y} {x : X} {y : Y}
  {D : Device} {f : X → ℤ} {v : X → ℕ} {π : Y → X}
  {r b c z : ℕ} {m n : Store} {body : Code}

variable {N M L : X → ℕ}

abbrev One (N : X → ℕ) := Σ x, Fin (N x)
abbrev Two (N M : X → ℕ) := Σ x, Fin (N x) × Fin (M x)
abbrev Three (N M L : X → ℕ) := Σ x, Fin (N x) × Fin (M x) × Fin (L x)

def one (C : Context X) (N : X → ℕ) : Scope C (Sigma.fst : One N → X) where
  watch y m := m 18 = y.2.val
  stable h e := (e _ (by decide)).trans h

def two (C : Context X) (N M : X → ℕ) : Scope C (Sigma.fst : Two N M → X) where
  watch y m := m 18 = y.2.1.val ∧ m 31 = ((y.2.2.val+1:ℕ):ℤ)
  stable h e := ⟨(e _ (by decide)).trans h.1,(e _ (by decide)).trans h.2⟩

def three (C : Context X) (N M L : X → ℕ) : Scope C (Sigma.fst : Three N M L → X) where
  watch y m :=
    m 18 = y.2.1.val ∧ m 31 = ((y.2.2.1.val+1:ℕ):ℤ) ∧ m 39 = ((y.2.2.2.val+1:ℕ):ℤ)
  stable h e := ⟨(e _ (by decide)).trans h.1,(e _ (by decide)).trans h.2.1,
    (e _ (by decide)).trans h.2.2⟩

theorem read_pos (e : Embeds E C π) (h : NatFast C N)
    (i : (y : Y) → Fin (N (π y))) (r : ℕ) (hr : r < E.first)
    (atRow : ∀ {y D m}, E.ready y D m → m r = ((i y).val:ℤ)) :
    NatFast E (fun y => (i y).val) :=
  NatFast.reg E r hr atRow ((e.bound h.word).of_le fun _ => (i _).isLt.le)

theorem read_cursor (e : Embeds E C π) (h : NatFast C N)
    (i : (y : Y) → Fin (N (π y))) (r : ℕ) (hr : r < E.first)
    (atRow : ∀ {y D m}, E.ready y D m → m r = (((i y).val+1:ℕ):ℤ)) :
    NatFast E (fun y => (i y).val) := by
  have h1 : NatFast E (fun y => (i y).val+1) :=
    NatFast.reg E r hr atRow ((e.bound h.word).of_le fun _ => (i _).isLt)
  exact (h1.sub (NatFast.const E 1)).change fun _ => Nat.add_sub_cancel _ _

theorem one_compile (low : C.first ≤ 40) (h : NatFast C N)
    (entry : X → ℕ → ℕ) (dst : ℕ) (hd : dst ≤ 40)
    (obtainable : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
      ∀ j : Y → ℕ, NatFast E j → (∀ y, j y < N (π y)) →
        NatFast E (fun y => entry (π y) (j y))) :
    ∃ body b, ∀ z ≥ b, ∀ x D, Enough C z x D → ∀ i < N x, ∀ m,
      C.ready x D m → Ram.Fits D.limit m → m 18 = (i:ℤ) →
      Achieves D body m (fee (C.n x) z) fun n =>
        n dst = entry x i ∧ Saves (C.fence x) dst m n := by
  let q := one C N
  have e := q.down low
  have i := read_pos e h Sigma.snd 18 (by change 18 < 40;decide) (fun h => h.2)
  obtain ⟨body,b,hb⟩ := compile_box (by exact le_rfl) (obtainable e _ i (fun y => y.2.isLt)) dst hd
  refine ⟨body,b,?_⟩
  intro z hz x D hs i hi m h fit h18
  exact hb z hz ⟨x,⟨i,hi⟩⟩ D m (hs.pull e) ⟨h,h18⟩ fit

theorem two_compile (low : C.first ≤ 40) (h : NatFast C N) (g : NatFast C M)
    (entry : X → ℕ → ℕ → ℕ)
    (obtainable : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
      ∀ i j : Y → ℕ, NatFast E i → (∀ y, i y < N (π y)) →
        NatFast E j → (∀ y, j y < M (π y)) →
        NatFast E (fun y => entry (π y) (i y) (j y))) :
    ∃ body b, ∀ z ≥ b, ∀ x D, Enough C z x D → ∀ i < N x, ∀ j < M x,
      AskPair (C.ready x D) D (C.fence x) body (fee (C.n x) z) i j (entry x i j) := by
  let q := two C N M
  have e := q.down low
  have i := read_pos e h (fun y => y.2.1) 18 (by change 18 < 40;decide) (fun h => h.2.1)
  have j := read_cursor e g (fun y => y.2.2) 31 (by change 31 < 40;decide) (fun h => h.2.2)
  obtain ⟨body,b,hb⟩ := compile_box (by exact le_rfl)
    (obtainable e _ _ i (fun y => y.2.1.isLt) j (fun y => y.2.2.isLt)) 38 (by decide)
  refine ⟨body,b,?_⟩
  intro z hz x D hs i hi j hj m h fit h18 h31
  exact hb z hz ⟨x,⟨i,hi⟩,⟨j,hj⟩⟩ D m (hs.pull e) ⟨h,h18,h31⟩ fit

end Word3.Probe.Link
