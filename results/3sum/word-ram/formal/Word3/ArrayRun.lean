import Word3.Representative

/-! Sequential stores at disjoint addresses. The first seventeen
registers can be used by the dictionary code. All live memory beyond
the visited segment and the compiler scratch area is preserved. -/
set_option autoImplicit false
namespace Word3.ArrayRun
open Ram
variable {X : Type} {C : Context X} {lo mid hi : X → ℕ} {P Q : X → Store → Prop}
    {N M A : X → ℕ} {x : X} {D : Device} {m u : Store}

def Frame (C : Context X) (lo hi : X → ℕ) (x : X) (m u : Store) :=
  ∀ i ≥ 17, i < C.first ∨ C.fence x ≤ i → i < lo x ∨ hi x ≤ i → u i = m i

def Stable (lo hi : X → ℕ) (P : X → Store → Prop) :=
  ∀ {x m u}, P x m → (∀ i, lo x ≤ i → i < hi x → u i = m i) → P x u

def Run (C : Context X) (N lo hi : X → ℕ) (P : X → Store → Prop) :=
  Does C N (fun x D m u => C.ready x D u ∧ Frame C lo hi x m u ∧ P x u)

theorem Run.imp (h : Run C N lo hi P) (f : ∀ x u, P x u → Q x u) :
    Run C N lo hi Q :=
  Does.imp h fun _ t => ⟨t.1,t.2.1,f _ _ t.2.2⟩

theorem Run.enlarge (h : Run C N lo hi P) {a b : X → ℕ}
    (l : ∀ x, a x ≤ lo x) (r : ∀ x, hi x ≤ b x) (g : ∀ x, N x ≤ M x) :
    Run C M a b P := by
  apply ((Does.widen h g).imp)
  rintro x D m u _ ⟨h₀,h₁,h₂⟩
  exact ⟨h₀,fun i l₀ e t => h₁ i l₀ e (by have := l x;have := r x;omega),h₂⟩

theorem Run.follow (h : Run C N lo mid P) (g : Run C M mid hi Q)
    (low : ∀ x, 17 ≤ C.fence x ∧ C.fence x ≤ lo x)
    (short : ∀ x, lo x ≤ mid x) (long : ∀ x, mid x ≤ hi x)
    (s : Stable lo mid P) : Run C (fun x => N x+M x) lo hi (fun x y => P x y ∧ Q x y) := by
  apply Does.seq h g (fun _ => rfl) (fun _ => rfl) (fun _ h => h.1)
  rintro x D m u y _ ⟨_,kf,p⟩ ⟨r,kg,q⟩
  have h₀ := low x
  have h₁ := short x
  have h₂ := long x
  refine ⟨r,?_,s p (fun i l r => kg i (by omega) (.inr (by omega)) (.inl r)),q⟩
  intro i h e a
  exact (kg i h e (by omega)).trans (kf i h e (by omega))

theorem Stable.and (p : Stable lo mid P) (q : Stable mid hi Q)
    (l : ∀ x, lo x ≤ mid x) (h : ∀ x, mid x ≤ hi x) :
    Stable lo hi (fun x u => P x u ∧ Q x u) := by
  rintro x m u ⟨a,b⟩ g
  exact ⟨p a (fun i hi lt => g i hi (lt.trans_le (h _))),
    q b (fun i hi lt => g i ((l _).trans hi) lt)⟩

def use (C : Context X) (lo hi : X → ℕ) (P : X → Store → Prop)
    (bound : ∀ x, C.fence x ≤ lo x) (s : Stable lo hi P) : Context X where
  n := C.n
  first := C.first
  fence := C.fence
  ready x D m := C.ready x D m ∧ P x m
  stable := fun ⟨r,h⟩ e =>
    ⟨C.stable r e,s h fun _ a _ => e _ (.inr ((bound _).trans a))⟩

theorem previous (b : ∀ x, C.fence x ≤ lo x) (s : Stable lo hi P) :
    Embeds (use C lo hi P b s) C id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.1⟩

theorem Run.bind {b : ∀ x, C.fence x ≤ lo x} {s : Stable lo mid P}
    (h : Run C N lo mid P) (g : Run (use C lo mid P b s) M mid hi Q)
    (l : ∀ x, lo x ≤ mid x) (r : ∀ x, mid x ≤ hi x) :
    Run C (fun x => N x+M x) lo hi (fun x y => P x y ∧ Q x y) := by
  apply Does.seq h g (fun _ => rfl) (fun _ => rfl) (fun _ t => ⟨t.1,t.2.2⟩)
  rintro x D m u y _ ⟨_,kf,_⟩ ⟨⟨ready,p⟩,kg,q⟩
  refine ⟨ready,?_,p,q⟩
  intro i hi e t
  have := l x
  have := r x
  exact (kg i hi e (by omega)).trans (kf i hi e (by omega))

end Word3.ArrayRun
