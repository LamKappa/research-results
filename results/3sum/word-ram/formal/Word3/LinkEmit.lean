import Word3.LinkCount

/-! Nested physical scans. The outer occurrence pointer is kept while
the inner directory is searched. The inner loop pays for every occurrence,
including visits with zero net effect. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {V : Type} [AddCommMonoid V] (P : V → Store → Prop)
    (used : V → ℕ) {R L : Spec}

def outer (R : Spec) (x : Store) (v : V) (y : Store) := P v y ∧ keepsOuter R.C R.N x y

def Calm (a : ℕ) := ∀ v, Stable a (P v)

omit [AddCommMonoid V] in
theorem outer_calm (hp : Calm P 32) (hl : 40 ≤ R.C) (x : Store) : Calm (outer P R x) 32 := by
  intro v n y hn he
  obtain ⟨h1,h2,h3⟩ := hn.2
  exact ⟨hp _ _ _ hn.1 he,(he 31 (by decide) (by decide)).trans h1,
    (he 26 (by decide) (by decide)).trans h2,
    fun j hj ht => (he j (by omega) (by omega)).trans (h3 _ hj ht)⟩

variable {A K : Type} [DecidableEq K] {xs : Finset A} {c : Codec K}
    {f : A → K} {item : ℕ → A}

theorem sum_used (es : List A) (debit : A → ℕ) (act : A → V)
    (h : ∀ a ∈ es, ∀ v, used (v+act a) ≤ used v + debit a) (v : V) :
    used (v+(es.map act).sum) ≤ used v + (es.map debit).sum := by
  induction es generalizing v with
  | nil => simp
  | cons a es ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,←add_assoc]
    exact (ih (fun e h' => h _ (List.mem_cons_of_mem _ h')) _).trans
      ((Nat.add_le_add_right (h _ List.mem_cons_self v) _).trans_eq (Nat.add_assoc _ _ _))

def visit (prep action : Code) := Code.seq prep (enumerate 32 action)

theorem visit_step (hp : Calm P 32) (hl : 40 ≤ R.C) (ha : L.a = 32)
    (tab : Rows L xs c f item) (k : K) (prep action : Code) (fee : ℕ)
    (hk : ∀ v, KeyFor (P v) D R L prep fee i (c.value k))
    (pay debit : A → ℕ) (act : A → V)
    (consume : ∀ a ∈ xs, f a=k → ∀ v, used (v+act a) ≤ used v + debit a)
    (emits : ∀ x : Store, x 31 = ((i+1:ℕ):ℤ) → x 26 = (R.C:ℤ) →
      ∀ j < L.N, item j ∈ xs → f (item j) = k →
      Apply (outer P R x) used (cursor 32) action D L.C L.N j
        (pay (item j)) (debit (item j)) (act (item j))) :
    Apply P used (cursor 24) (visit prep action) D R.C R.N i
       (fee+priced L.d (Radix.search c xs f k).items pay+1)
       ((Radix.search c xs f k).items.map debit).sum
       ((Radix.search c xs f k).items.map act).sum := by
  intro v m fit live h31 h26 cap
  obtain ⟨n,t₀,r₀,c₀,hn,_,h38,hkeep,t,ht⟩ := hk v m live fit h31 h26
  have hkey : n (L.a+6) = (c.value k:ℤ) := by rw [ha];exact h38
  have hs := outer_calm P hp hl m
  have hc : ∀ v, Stable L.a (outer P R m v) := by rw [ha];exact hs
  have hstep (j : ℕ) (hj : j < L.N) (hr : item j ∈ xs) (he : f (item j) = k) :
      Apply (outer P R m) used (cursor L.a) action D L.C L.N j
        (pay (item j)) (debit (item j)) (act (item j)) := by
    rw [ha]
    exact emits m h31 h26 j hj hr he
  have hg := gather (outer P R m) used action ht (r₀.safe fit) tab k hkey
    hc pay debit act consume hstep v ⟨hn,hkeep⟩ cap
  rw [ha] at hg
  obtain ⟨y,t₁,r₁,c₁,⟨py,hy⟩,_,_⟩ := hg
  exact ⟨_,_,r₀.seq r₁,by omega,py,hy⟩

end Word3.Probe.Link
