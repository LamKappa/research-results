import RP.Tempo.Machine

namespace Tempo
variable {I J : Type} {m : Scale} {x y z w : I → Word}

theorem Runs.space {p : Program} (h : Runs m p x y) :
    Measured (fun i => m.size (x i)) m y := by
  apply Small.mono h.2
  intro i
  rw [← h.1 i]
  exact p.delivers _ _

namespace Fast

theorem space (h : Fast m x y) : Measured (fun i => m.size (x i)) m y :=
  let ⟨_,hp⟩ := h
  hp.space

theorem bound (h : Fast m x y) (hx : Measured s m x) : Measured s m y :=
  (hx.cost.trans h.space.cost)

theorem pull (h : Fast m x y) (a : J → I) :
    Fast m (fun j => x (a j)) (fun j => y (a j)) := by
  obtain ⟨p,hp,hq⟩ := h
  exact ⟨p,fun _ => hp _,hq.pull a⟩

theorem change (h : Fast m x y) (he : ∀ i,y i=z i) : Fast m x z := by
  rw [funext he] at h
  exact h

theorem atom (a : Op) (eq : ∀ i, a.effect (x i)=y i)
    (hy : Measured (fun i => m.size (x i)) m y) : Fast m x y := by
  refine ⟨.atom a,fun i => ?_,?_⟩
  · exact eq i
  have hb := Measured.toll (Measured.unit x) hy
  exact hb.mono fun i => by simp only [Program.run,pay,eq,Nat.zero_add,le_refl]

theorem self (m : Scale) (x : I → Word) : Fast m x x :=
  atom .copy (fun _ => rfl) (Measured.unit _)

theorem fixed (m : Scale) (x : I → Word) (c : Word) :
    Fast m x (fun _ => c) :=
  atom (.literal c) (fun _ => rfl) (Measured.fixed ..)

theorem thenDo (h : Fast m x y) (g : Fast m y z) : Fast m x z := by
  have hy := h.space
  have hz := g.bound hy
  obtain ⟨a,ha,ca⟩ := h
  obtain ⟨b,hb,cb⟩ := g
  refine ⟨.seq a b,fun i => ?_,?_⟩
  · simp only [Program.run,pay,ha,hb]
  refine ((ca.add (hy.cost.trans cb)).add ((Measured.unit x).toll hz)).mono ?_
  intro i
  simp only [Program.run,pay,ha,hb,le_refl]

theorem both (h : Fast m x y) (g : Fast m x z) :
    Fast m x (fun i => pair (y i) (z i)) := by
  have hy := h.space.pair_up g.space
  obtain ⟨a,ha,ca⟩ := h
  obtain ⟨b,hb,cb⟩ := g
  refine ⟨.fork a b,fun i => ?_,?_⟩
  · simp only [Program.run,pay,ha,hb]
  refine ((ca.add cb).add ((Measured.unit x).toll hy)).mono ?_
  intro i
  simp only [Program.run,pay,ha,hb,le_refl]

theorem left (h : Fast m x (fun i => pair (y i) (z i))) : Fast m x y :=
  h.thenDo (atom .firstField (fun _ => first_pair ..)
    ((Measured.unit _).crop (fun _ => m.left ..)))

theorem right (h : Fast m x (fun i => pair (y i) (z i))) : Fast m x z :=
  h.thenDo (atom .nextField (fun _ => rest_pair ..)
    ((Measured.unit _).crop (fun _ => m.right ..)))

theorem lift {p : I → Prop} (h : Fast m x y) :
    Fast m (fun i : Subtype p => x i.val) (fun i => y i.val) := h.pull _

theorem casesOn {p : I → Prop} [DecidablePred p]
    (ht : Fast m x (fun i => flag (p i)))
    (hy : Fast m (fun i : Subtype p => x i) (fun i => y i))
    (hn : Fast m (fun i : Subtype (fun i => ¬p i) => x i) (fun i => y i)) :
    Fast m x y := by
  have hs : Measured (fun i => m.size (x i)) m y :=
    Small.extend (p:=p) hy.space hn.space
  obtain ⟨c,hc,bc⟩ := ht
  obtain ⟨a,ha,ba⟩ := hy
  obtain ⟨b,hb,bb⟩ := hn
  refine ⟨.branch c a b,fun i => ?_,?_⟩
  · by_cases e : p i
    · simp only [Program.run,pay,hc,flag,ite_eq_left e,ite_true]
      exact ha ⟨i,e⟩
    · have he : ([0]:Word) ≠ [1] := by simp
      simp only [Program.run,pay,hc,flag,ite_eq_right e,ite_eq_right he]
      exact hb ⟨i,e⟩
  have hd : Small (fun i => m.size (x i)) (fun i => if p i then (a.run m (x i)).2
      else (b.run m (x i)).2) := by
    apply Small.extend (p:=p)
    · exact ba.mono fun i => by simp only [ite_eq_left i.property,le_refl]
    exact bb.mono fun i => by simp only [ite_eq_right i.property,le_refl]
  refine ((bc.add hd).add ((Measured.unit x).toll hs)).mono ?_
  intro i
  by_cases e : p i
  · have hh : (a.run m (x i)).1=y i := ha ⟨i,e⟩
    simp only [Program.run,pay,hc,flag,ite_eq_left e,ite_true,hh,le_refl]
  · have he : ([0]:Word) ≠ [1] := by simp
    have hh : (b.run m (x i)).1=y i := hb ⟨i,e⟩
    simp only [Program.run,pay,hc,flag,ite_eq_right e,ite_eq_right he,hh,le_refl]

end Fast
end Tempo
