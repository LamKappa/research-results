import RealT4.Scatter

noncomputable section
namespace RealT4.AP
open RealT4.Machine

def qEdge (D K : ℕ) (q : Query) : Edge := (finish D K q,q.2.1,1)
def yEdge (y : Right) : Edge := (y.2.1,y.1,y.2.2)
def xEdge (D K : ℕ) (x : Left) : Edge := (x.2.1,start D K x,x.2.2.2)

def qGate : Gate (Limits × Query) Edge :=
  .pair (.nat .mul (.nat .add (.nat .mul (.fst R) (.fst L)) (.snd (.snd R))) (.snd L))
    (.pair (.fst (.snd R)) (.diff (.lit 1) (.lit 0)))
def yGate : Gate (Limits × Right) Edge :=
  .pair (.fst (.snd R)) (.pair (.fst R) (.snd (.snd R)))
def xGate : Gate (Limits × Left) Edge :=
  .pair (.fst (.snd R)) (.pair
    (.nat .add (.nat .mul (.nat .mul (.fst R) (.fst L)) (.snd L)) (.fst (.snd (.snd R))))
    (.snd (.snd (.snd R))))

variable {M h A D K b W : ℕ} {X : List Left} {Y : List Right} {Q : List Query}

/-- All constraints apply to a *prepared* group. X and Q already use the same
AP-free code. Raw weights may have either sign and may cancel completely. -/
structure Ready (M h A D K b W : ℕ) (X : List Left) (Y : List Right) (Q : List Query)
    extends Valid A D K X Q, Spec M h where
  pd : 0 < D
  pk : 0 < K
  span : 2*A*D*K ≤ M
  bsize : b+1 ≤ M
  radix : 2^(b+1) ≤ M
  dig : limit X Y Q W < 2^b
  sw : W ≤ M
  xl : ∀ x ∈ X, x.2.1 ≤ M ∧ x.2.2.2.natAbs ≤ W
  yl : ∀ y ∈ Y, y.1 ≤ M ∧ y.2.1 ≤ M ∧ y.2.2.natAbs ≤ W
  ql : ∀ q ∈ Q, q.2.1 ≤ M

theorem Ready.q_pos (s : Ready M h A D K b W X Y Q) {q} (hq : q ∈ Q) :
    finish D K q < 2*A*D*K := by
  obtain ⟨ha,hj⟩ := s.qp q hq
  simpa [place,finish] using place_bound (show q.1 < 2*A by omega) hj s.pk

theorem Ready.x_pos (s : Ready M h A D K b W X Y Q) {x} (hx : x ∈ X) :
    start D K x < 2*A*D*K := by
  obtain ⟨ha,hj⟩ := s.xp x hx
  simpa [place,start] using place_bound (show x.1 < 2*A by omega) s.pd hj

theorem Ready.q_ok (s : Ready M h A D K b W X Y Q) :
    EdgesValid M Q (qEdge D K) := by
  refine ⟨fun q hq => (s.q_pos hq).le.trans s.span, s.ql, ?_⟩
  intro _ _
  exact le_trans (by decide : 1 ≤ 2) s.two

theorem Ready.y_ok (s : Ready M h A D K b W X Y Q) : EdgesValid M Y yEdge :=
  ⟨fun y hy => (s.yl y hy).2.1,fun y hy => (s.yl y hy).1,
   fun y hy => (s.yl y hy).2.2.trans s.sw⟩

theorem Ready.x_ok (s : Ready M h A D K b W X Y Q) : EdgesValid M X (xEdge D K) :=
  ⟨fun x hx => (s.xl x hx).1,fun _ hx => (s.x_pos hx).le.trans s.span,
    fun x hx => (s.xl x hx).2.trans s.sw⟩

theorem Ready.q_safe (s : Ready M h A D K b W X Y Q) (q) (hq : q ∈ Q) :
    qGate.safe M ((D,K),q) := by
  have he := (s.q_pos hq).le.trans s.span
  unfold finish at he
  have ha := le_trans (Nat.le_mul_of_pos_right _ s.pk) he
  have hb := s.two
  simp only [qGate, Gate.safe, Gate.val,Arith.act,true_and]
  change ((q.1*D ≤ M ∧ q.1*D+q.2.2 ≤ M) ∧ (q.1*D+q.2.2)*K ≤ M) ∧ (1 ≤ M ∧ 0 ≤ M)
  omega

theorem Ready.x_safe (s : Ready M h A D K b W X Y Q) (x) (hx : x ∈ X) :
    xGate.safe M ((D,K),x) := by
  have he := (s.x_pos hx).le.trans s.span
  unfold start at he
  have ha := Nat.le_mul_of_pos_right (x.1*D) s.pk
  simp only [xGate, Gate.safe, Gate.val,Arith.act,true_and,and_true]
  change (x.1*D ≤ M ∧ x.1*D*K ≤ M) ∧ x.1*D*K+x.2.2.1 ≤ M
  omega

def Pows (k : ℕ) (δ : ℝ) (i : ℕ) := δ*2^(k*i)

def colTab (h D K k : ℕ) (δ : ℝ) (Q : List Query) :=
  table h (Pows k δ) (qEdge D K) Q
def keyTab (h : ℕ) (Y : List Right) (V : ℕ → ℝ) :=
  table h V yEdge Y
def termTab (h D K : ℕ) (X : List Left) (V : ℕ → ℝ) :=
  table h V (xEdge D K) X

theorem Ready.col_tab (s : Ready M h A D K b W X Y Q) (k : ℕ) (δ : ℝ) :
    Represents M h (colTab h D K k δ Q) (cols D K k δ Q) := by
  intro j hj
  rw [colTab, table_spec s.toSpec _ s.q_ok j hj]
  simp [sumTo,qEdge,edgeVal,Pows,cols]

theorem Ready.key_tab (s : Ready M h A D K b W X Y Q) (V : ℕ → ℝ) :
    Represents M h (keyTab h Y V) (keys Y V) := by
  intro j hj
  exact table_spec s.toSpec _ s.y_ok j hj

theorem final_suffix (D K k : ℕ) (X : List Left) (V : ℕ → ℝ) :
    suffix k X (fun x => edgeVal V (xEdge D K x)) 0 = evalZ D K k X V := by
  simp [suffix,edgeVal,xEdge,evalZ]

end RealT4.AP
