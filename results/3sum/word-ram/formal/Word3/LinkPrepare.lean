import Word3.LinkFrame

/-! The two key programs have the same interface for counting and
updating. They depend only on the fixed inputs and the current physical
row numbers. Neither program sees a list of already matched tuples. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {A : Type} {S : Array A} {R T : Spec} {P : Store → Prop} {f : ℕ}

def Ask (P : Store → Prop) (D : Device) (f : ℕ) (body : Code) (fee i z : ℕ) :=
  ∀ m, P m → Fits D.limit m → m 18 = (i:ℤ) →
    Achieves D body m fee fun n => n 30 = z ∧ Saves f 30 m n

def AskPair (P : Store → Prop) (D : Device) (f : ℕ) (body : Code) (fee i j z : ℕ) :=
  ∀ m, P m → Fits D.limit m → m 18 = (i:ℤ) → m 31 = ((j+1:ℕ):ℤ) →
    Achieves D body m fee fun n => n 38 = z ∧ Saves f 38 m n

def Extract (P : Store → Prop) (D : Device) (f : ℕ) (S : Array A)
    (body : Code) (fee i j e δ : ℕ) (accept : Prop) (k : A) (x y : ℤ) :=
  ∀ m, P m → Fits D.limit m → m 18 = (i:ℤ) → m 31 = ((j+1:ℕ):ℤ) →
    m 39 = ((e+1:ℕ):ℤ) →
    Achieves D body m fee fun n => Decoded S δ accept k x y n ∧ Saves f 40 m n

variable {b : Code} {fee : ℕ}

theorem Layout.first (p : Layout D f R T S) (h : Stays f S P)
    (h1 : Ask P D f b fee i z) :
    RequestKey (Warm P D R T) D R b fee i z := by
  intro m w fit hr
  refine (h1 m w.context fit hr).imp fun n hn => ?_
  have q := p.warm h w hn.2 (.inl rfl)
  exact ⟨q,(hn.2.1 _ le_rfl (by decide) (by decide)).trans hr,
    hn.2.1 _ (by decide) (by decide) (by decide),hn.1,q.outer⟩

theorem Layout.pair (p : Layout D f R T S) (h : Stays f S P)
    (h2 : AskPair P D f b fee i j z) :
    KeyFor (AtRow (Warm P D R T) i) D R T b fee j z := by
  intro m w fit hr _
  refine (h2 m w.1.context fit w.2 hr).imp fun n hn => ?_
  have q := p.warm h w.1 hn.2 (.inr (.inl rfl))
  exact ⟨⟨q,(hn.2.1 _ le_rfl (by decide) (by decide)).trans w.2⟩,
    hn.2.1 _ (by decide) (by decide) (by decide),hn.1,
    ⟨hn.2.1 _ (by decide) (by decide) (by decide),hn.2.1 _ (by decide) (by decide) (by decide),
      fun _ hj _ => hn.2.2 _ (p.spaceR.1.trans hj)⟩,q.inner⟩

theorem Layout.first_buffer (p : Layout D f R T S) (h : Stays f S P)
    (h1 : Ask P D f b fee i z) (v : State A) :
    RequestKey (Buffering P D R T S v) D R b fee i z := by
  intro m w fit hr
  refine (h1 m w.1.context fit hr).imp fun n hn => ?_
  have q := p.warm h w.1 hn.2 (.inl rfl)
  exact ⟨⟨q,p.held w.2 hn.2.2⟩,(hn.2.1 _ le_rfl (by decide) (by decide)).trans hr,
    hn.2.1 _ (by decide) (by decide) (by decide),hn.1,q.outer⟩

theorem Layout.pair_buffer (p : Layout D f R T S) (h : Stays f S P)
    (h2 : AskPair P D f b fee i j z) (v : State A) :
    KeyFor (PAt (Buffering P D R T S) i v) D R T b fee j z := by
  intro m w fit hr _
  refine (h2 m w.1.1.context fit w.2 hr).imp fun n hn => ?_
  have q := p.warm h w.1.1 hn.2 (.inr (.inl rfl))
  exact ⟨⟨⟨q,p.held w.1.2 hn.2.2⟩,(hn.2.1 _ le_rfl (by decide) (by decide)).trans w.2⟩,
    hn.2.1 _ (by decide) (by decide) (by decide),hn.1,
    ⟨hn.2.1 _ (by decide) (by decide) (by decide),hn.2.1 _ (by decide) (by decide) (by decide),
      fun _ hj _ => hn.2.2 _ (p.spaceR.1.trans hj)⟩,q.inner⟩

end Word3.Probe.Link
