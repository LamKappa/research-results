import RP.Tempo.SyncTrace
/-! An external tariff may depend on the input occurrence. It is not
  encoded in the input word and cannot be examined by the program. -/
namespace Tempo.Joint
variable {I : Type} {s : I → ℕ} {x y : I → Word} {m : I → Scale}

def Measured (s : I → ℕ) (m : I → Scale) (x : I → Word) := Small s fun i => (m i).size (x i)

namespace Measured
theorem unit (x : I → Word) : Measured (fun i => (m i).size (x i)) m x := Small.refl _

theorem fixed (s : I → ℕ) (x : Word) : Measured s m (fun _ => x) :=
  (Small.const _ (Scale.cells.size x + Scale.limbs.size x)).mono fun i => by
    cases he : m i <;> dsimp only <;> omega

theorem pair_up (hx : Measured s m x) (hy : Measured s m y) :
    Measured s m (fun i => pair (x i) (y i)) :=
  ((Small.add (Small.const _ 4) ((Small.const _ 2).mul hx)).add hy).mono
    (fun i => (m i).upper ..)

theorem toll (hx : Measured s m x) (hy : Measured s m y) :
    Small s (fun i => (m i).fee (x i) (y i)) :=
  ((Small.add hx hy).add (Small.const _ 2)).pow 8

theorem crop (hz : Measured s m y) (hk : ∀ i,(m i).size (x i) ≤ (m i).size (y i)) :
    Measured s m x := Small.mono hz hk

theorem cost (hx : Measured s m x) : Small s (fun i => (m i).size (x i)) := hx

theorem pull (hx : Measured s m x) {J : Type} (j : J → I) :
    Measured (fun i => s (j i)) (fun i => m (j i)) (fun i => x (j i)) := hx.cost.pull j

end Measured
end Tempo.Joint

namespace Tempo.Joint
def Runs {I : Type} (m : I → Scale) (p : Program) (x y : I → Word) :=
  (∀ i, (p.run (m i) (x i)).1=y i) ∧ Small (fun i => (m i).size (x i)) (fun i => (p.run (m i) (x i)).2)

def Fast {I : Type} (m : I → Scale) (x y : I → Word) := ∃ p : Program,Runs m p x y ∧ ∀ i,Plain p (x i) (y i)


variable {I J : Type} {m : I → Scale} {x y z w : I → Word}

theorem Runs.space {p : Program} (h : Runs m p x y) :
    Measured (fun i => (m i).size (x i)) m y := by
  apply Small.mono h.2
  intro i
  rw [← h.1 i]
  exact p.delivers _ _

namespace Fast

theorem space (h : Fast m x y) : Measured (fun i => (m i).size (x i)) m y :=
  let ⟨_,hp⟩ := h
  hp.1.space

theorem bound (h : Fast m x y) (hx : Measured s m x) : Measured s m y :=
  (hx.cost.trans h.space.cost)

theorem pull (h : Fast m x y) (a : J → I) :
    Fast (fun j => m (a j)) (fun j => x (a j)) (fun j => y (a j)) := by
  obtain ⟨p,⟨hp,hq⟩,hp'⟩ := h
  exact ⟨p,⟨fun _ => hp _,hq.pull a⟩,fun _ => hp' _⟩

theorem change (h : Fast m x y) (he : ∀ i,y i=z i) : Fast m x z := by
  rw [funext he] at h
  exact h

theorem atom (a : Op) (ok : ∀ i,Eligible a (x i)) (eq : ∀ i, a.effect (x i)=y i)
    (hy : Measured (fun i => (m i).size (x i)) m y) : Fast m x y := by
  refine ⟨.atom a,⟨fun i => ?_,?_⟩,fun i => Plain.op (ok i) (eq i)⟩
  · exact eq i
  have hb := Measured.toll (Measured.unit x) hy
  exact hb.mono fun i => by simp only [Program.run,pay,eq,Nat.zero_add,le_refl]

theorem self (m : I → Scale) (x : I → Word) : Fast m x x :=
  atom .copy (fun _ => trivial) (fun _ => rfl) (Measured.unit _)

theorem fixed (m : I → Scale) (x : I → Word) (c : Word) :
    Fast m x (fun _ => c) :=
  atom (.literal c) (fun _ => trivial) (fun _ => rfl) (Measured.fixed ..)

theorem thenDo (h : Fast m x y) (g : Fast m y z) : Fast m x z := by
  have hy := h.space
  have hz := g.bound hy
  obtain ⟨a,⟨ha,ca⟩,ea⟩ := h
  obtain ⟨b,⟨hb,cb⟩,eb⟩ := g
  refine ⟨.seq a b,⟨fun i => ?_,?_⟩,fun i => (ea i).seq (eb i)⟩
  · simp only [Program.run,pay,ha,hb]
  refine ((ca.add (hy.cost.trans cb)).add ((Measured.unit x).toll hz)).mono ?_
  intro i
  simp only [Program.run,pay,ha,hb,le_refl]

theorem both (h : Fast m x y) (g : Fast m x z) :
    Fast m x (fun i => pair (y i) (z i)) := by
  have hy := h.space.pair_up g.space
  obtain ⟨a,⟨ha,ca⟩,ea⟩ := h
  obtain ⟨b,⟨hb,cb⟩,eb⟩ := g
  refine ⟨.fork a b,⟨fun i => ?_,?_⟩,fun i => (ea i).fork (eb i)⟩
  · simp only [Program.run,pay,ha,hb]
  refine ((ca.add cb).add ((Measured.unit x).toll hy)).mono ?_
  intro i
  simp only [Program.run,pay,ha,hb,le_refl]

theorem left (h : Fast m x (fun i => pair (y i) (z i))) : Fast m x y :=
  h.thenDo (atom .firstField (fun _ => tagged ..) (fun _ => first_pair ..)
    ((Measured.unit _).crop (fun i => (m i).left ..)))

theorem right (h : Fast m x (fun i => pair (y i) (z i))) : Fast m x z :=
  h.thenDo (atom .nextField (fun _ => tagged ..) (fun _ => rest_pair ..)
    ((Measured.unit _).crop (fun i => (m i).right ..)))

theorem lift {p : I → Prop} (h : Fast m x y) :
    Fast (fun t => m t.val) (fun i : Subtype p => x i.val) (fun i => y i.val) := h.pull _

theorem casesOn {p : I → Prop} [DecidablePred p]
    (ht : Fast m x (fun i => flag (p i)))
    (hy : Fast (fun t => m t.val) (fun i : Subtype p => x i) (fun i => y i))
    (hn : Fast (fun t => m t.val) (fun i : Subtype (fun i => ¬p i) => x i) (fun i => y i)) :
    Fast m x y := by
  have hs : Measured (fun i => (m i).size (x i)) m y :=
    Small.extend (p:=p) hy.space hn.space
  obtain ⟨c,⟨hc,bc⟩,ec⟩ := ht
  obtain ⟨a,⟨ha,ba⟩,ea⟩ := hy
  obtain ⟨b,⟨hb,bb⟩,eb⟩ := hn
  have good (i : I) : Plain (.branch c a b) (x i) (y i) := by
    have h : Plain c (x i) (flag (p i)) := ec i
    by_cases e : p i
    · rw [flag,ite_eq_left e] at h; exact h.yes (ea ⟨i,e⟩) _
    rw [flag,ite_eq_right e] at h; exact h.no (eb ⟨i,e⟩) _
  refine ⟨.branch c a b,⟨fun i => ?_,?_⟩,good⟩
  · by_cases e : p i
    · simp only [Program.run,pay,hc,flag,ite_eq_left e,ite_true]
      exact ha ⟨i,e⟩
    · have he : ([0]:Word) ≠ [1] := by simp
      simp only [Program.run,pay,hc,flag,ite_eq_right e,ite_eq_right he]
      exact hb ⟨i,e⟩
  have hd : Small (fun i => (m i).size (x i)) (fun i => if p i then (a.run (m i) (x i)).2
      else (b.run (m i) (x i)).2) := by
    apply Small.extend (p:=p)
    · exact ba.mono fun i => by simp only [ite_eq_left i.property,le_refl]
    exact bb.mono fun i => by simp only [ite_eq_right i.property,le_refl]
  refine ((bc.add hd).add ((Measured.unit x).toll hs)).mono ?_
  intro i
  by_cases e : p i
  · have hh : (a.run (m i) (x i)).1=y i := ha ⟨i,e⟩
    simp only [Program.run,pay,hc,flag,ite_eq_left e,ite_true,hh,le_refl]
  · have he : ([0]:Word) ≠ [1] := by simp
    have hh : (b.run (m i) (x i)).1=y i := hb ⟨i,e⟩
    simp only [Program.run,pay,hc,flag,ite_eq_right e,ite_eq_right he,hh,le_refl]

end Fast
end Tempo.Joint

namespace Tempo.Joint
open QCode
variable {I J : Type} {A B : I → Type}
  [∀ i, QCode (A i)] [∀ i, QCode (B i)]
  {m : I → Scale} {x y : I → Word} {v : (i : I) → A i} {w : (i : I) → B i}

def Ready (m : I → Scale) (x : I → Word) {A : I → Type} [∀ i, QCode (A i)]
    (v : ∀ i, A i) := Fast m x (fun i => word (v i))

namespace Ready

theorem start (m : I → Scale) (v : ∀ i,A i) :
    Ready m (fun i => word (v i)) v := Fast.self .. 

theorem use (h : Ready m x v) : Fast m x (fun i => word (v i)) := h

theorem space (h : Ready m x v) :
    Small (fun i => (m i).size (x i)) (fun i => room (m i) (v i)) :=
  h.use.space

theorem pull (h : Ready m x v) (j : J → I) :
    Ready (fun i => m (j i)) (fun i => x (j i)) (fun i => v (j i)) := h.use.pull _

theorem change (h : Ready m x v) {v' : (i : I) → A i} (e : ∀ i,v i=v' i) :
    Ready m x v' := by rw [← funext e]; exact h

theorem after (h : Fast m x y) (g : Ready m y v) : Ready m x v :=
  h.thenDo g

theorem zip (h : Ready m x v) (g : Ready m x w) :
    Ready m x (fun i => (v i,w i)) := h.use.both g

theorem cons {l : (i:I) → List (A i)} (h : Ready m x v) (g : Ready m x l) :
    Ready m x (fun i => v i :: l i) := h.use.both g

theorem nil (m : I → Scale) (x : I → Word) (A : I → Type) [∀ i,QCode (A i)] :
    Ready m x (fun i => ([] : List (A i))) := Fast.fixed _ _ []

theorem proj1 {z : ∀ i,A i × B i} (h : Ready m x z) :
    Ready m x (fun i => (z i).1) :=
  Fast.left (z:=fun i => word (z i).2) h

theorem proj2 {z : ∀ i,A i × B i} (h : Ready m x z) :
    Ready m x (fun i => (z i).2) :=
  Fast.right (y:=fun i => word (z i).1) h

end Ready
end Tempo.Joint
