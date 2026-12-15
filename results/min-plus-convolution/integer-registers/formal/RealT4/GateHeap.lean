import RealT4.Heap

noncomputable section
namespace RealT4.Machine

/-- Every address in the input already exists. A fixed number of new cells is
available per primitive. Subexpressions are supplied the same input pointer. -/
def Live (M : ℕ) (a b : Data) (n : ℕ) :=
  ∀ H, Sound M H → Has H a → More M H b n

variable {M n m t : ℕ} {a b c d : Data}

theorem Live.relax (l : Live M a b n) (h : n ≤ t) : Live M a b t :=
  fun H s x => (l H s x).relax h

theorem Live.seq (u : Live M a b n) (v : Live M b c m) (h : n+m ≤ t) :
    Live M a c t := by
  intro H s x
  obtain ⟨J,e,hj,y⟩ := u H s x
  exact (v J hj y).prev e h

theorem Live.one (u : Live M a b n)
    (f : ∀ {H}, Sound M H → Has H b → More M H c 1) : Live M a c (n+1) :=
  u.seq (m:=1) (fun _ s x => f s x) le_rfl

theorem Live.two (u : Live M a b n) (v : Live M a c m)
    (f : ∀ {H}, Sound M H → Has H b → Has H c → More M H d 1) :
    Live M a d (n+m+1) := by
  intro H s x
  obtain ⟨J,e,sj,y⟩ := u H s x
  obtain ⟨K,e',sk,z⟩ := v J sj (x.ext e)
  exact (f sk (y.ext e') z).prev (e.join e' le_rfl) le_rfl

theorem Live.pair (u : Live M a b n) (v : Live M a c m) :
    Live M a (.pair b c) (n+m+1) := u.two v newPair

theorem Live.id (M : ℕ) (a : Data) : Live M a a 0 :=
  fun _ s x => More.already s x _

theorem Live.left (a b : Data) (M : ℕ) : Live M (.pair a b) a 0 :=
  fun _ s x => More.already s x.left _
theorem Live.right (a b : Data) (M : ℕ) : Live M (.pair a b) b 0 :=
  fun _ s x => More.already s x.right _

private theorem leftMem [Fmt X] {H : Heap} {t : Tree X} (s : Sound M H)
    (h : Has H (pack t)) : More M H (pack t.left) 1 := by
  cases t with
  | empty | tip => exact newNil s
  | node a b => exact More.already s (Has.left (a:=pack a) (b:=pack b) h) _

private theorem rightMem [Fmt X] {H : Heap} {t : Tree X} (s : Sound M H)
    (h : Has H (pack t)) : More M H (pack t.right) 1 := by
  cases t with
  | empty | tip => exact newNil s
  | node a b => exact More.already s (Has.right (a:=pack a) (b:=pack b) h) _

private theorem getMem [Fmt X] {H : Heap} {t : Tree X} {z : X} (s : Sound M H)
    (h : Has H (pack t)) (w : Has H (pack z)) : More M H (pack (t.get z)) 1 := by
  cases t with
  | empty | node => exact More.already s w _
  | tip a => exact More.already s (Has.child (a:=pack a) h) _

private theorem headMem [Fmt X] {H : Heap} {l : List X} {z : X} (s : Sound M H)
    (h : Has H (pack l)) (w : Has H (pack z)) : More M H (pack (l.headD z)) 1 := by
  cases l with
  | nil => exact More.already s w _
  | cons x xs => exact More.already s (Has.left (a:=pack x) (b:=pack xs) h) _

private theorem tailMem [Fmt X] {H : Heap} {l : List X} (s : Sound M H)
    (h : Has H (pack l)) : More M H (pack l.tail) 1 := by
  cases l with
  | nil => exact More.already s h _
  | cons x xs => exact More.already s (Has.right (a:=pack x) (b:=pack xs) h) _

theorem Gate.store [Fmt X] [Fmt Y] (g : Gate X Y) (x : X) (hs : g.safe M x) :
    Live M (pack x) (pack (g.val x)) g.size := by
  induction g <;> simp only [Gate.val, Gate.safe, Gate.size] at hs ⊢
  case arg => exact (Live.id _ _).relax (by decide)
  case lit n => exact fun _ s _ => newNat s hs
  case fst a ih => exact (ih hs).one (fun s h => More.already s h.left _)
  case snd a ih => exact (ih hs).one (fun s h => More.already s h.right _)
  case pair a b i j => exact (i hs.1).pair (j hs.2)
  case nat o a b i j => exact (i hs.1).two (j hs.2.1) (fun s _ _ => newNat s hs.2.2)
  case diff a b i j =>
    apply (i hs.1).two (j hs.2)
    intro H s w z
    have hw : a.val x ≤ M := w.small s
    have hz : b.val x ≤ M := z.small s
    exact newInt s (show ((a.val x:ℤ)-b.val x).natAbs ≤ M by omega)
  case mag g ih => exact (ih hs).one (fun s w => newNat s (w.small s))
  case neg g ih => exact (ih hs).one (fun s _ => newBool s _)
  case eqn a b i j => exact (i hs.1).two (j hs.2) (fun s _ _ => newBool s _)
  case ltn a b i j => exact (i hs.1).two (j hs.2) (fun s _ _ => newBool s _)
  case add a b i j => exact (i hs.1).two (j hs.2) (fun s _ _ => newReal s _)
  case sub a b i j => exact (i hs.1).two (j hs.2) (fun s _ _ => newReal s _)
  case lt a b i j => exact (i hs.1).two (j hs.2) (fun s _ _ => newBool s _)
  case branch g a b i j k =>
    intro H s u
    obtain ⟨J,e,sj,_⟩ := i hs.1 H s u
    split <;> rename_i he
    · exact (j (by simpa [he] using hs.2) J sj (u.ext e)).prev e (by omega)
    · exact (k (by simpa [he] using hs.2) J sj (u.ext e)).prev e (by omega)
  case empty => exact fun _ s _ => newNil s
  case tip g i => exact (i hs).one newLeaf
  case node a b i j => exact (i hs.1).pair (j hs.2)
  case left g i => exact (i hs).one (leftMem (t:=g.val x))
  case right g i => exact (i hs).one (rightMem (t:=g.val x))
  case get a b i j => exact (i hs.1).two (j hs.2) (getMem (t:=a.val x) (z:=b.val x))
  case nil => exact fun _ s _ => newNil s
  case cons a b i j => exact (i hs.1).pair (j hs.2)
  case isNil a i => exact (i hs).one (fun s _ => newBool s _)
  case head a b i j => exact (i hs.1).two (j hs.2) (headMem (l:=a.val x) (z:=b.val x))
  case tail a i => exact (i hs).one (tailMem (l:=a.val x))

end RealT4.Machine
