import StaticCore.StackBasis

namespace OnlineRTSP.Stack
variable {I J : Type} {n : I → Nat} {x y z : I → Expr} {a b : I → Nat}

def Bounded (n a : I → Nat) := ∃ p : Poly, ∀ i, a i ≤ p.atN (n i)

theorem Bounded.base (n : I → Nat) : Bounded n n :=
  ⟨.var,fun _ => Nat.le_refl _⟩

theorem Bounded.const (n : I → Nat) (d : Nat) : Bounded n (fun _ => d) :=
  ⟨.const d,fun _ => Nat.le_refl _⟩

theorem Bounded.le (h : Bounded n a) (hb : ∀ i, b i ≤ a i) : Bounded n b := by
  obtain ⟨p,h⟩ := h
  exact ⟨p,fun i => Nat.le_trans (hb i) (h i)⟩

theorem Bounded.plus (ha : Bounded n a) (hb : Bounded n b) :
    Bounded n (fun i => a i+b i) := by
  obtain ⟨p,h⟩ := ha
  obtain ⟨q,g⟩ := hb
  exact ⟨p+q,fun i => Nat.add_le_add (h i) (g i)⟩

theorem Bounded.times (ha : Bounded n a) (hb : Bounded n b) :
    Bounded n (fun i => a i*b i) := by
  obtain ⟨p,h⟩ := ha
  obtain ⟨q,g⟩ := hb
  exact ⟨p*q,fun i => Nat.mul_le_mul (h i) (g i)⟩

theorem Bounded.reindex (h : Bounded n a) (f : J → I) :
    Bounded (fun j => n (f j)) (fun j => a (f j)) := by
  obtain ⟨p,h⟩ := h
  exact ⟨p,fun j => h (f j)⟩

theorem Bounded.scale (h : Bounded a b) (h' : Bounded n a) : Bounded n b := by
  obtain ⟨p,f⟩ := h
  obtain ⟨q,g⟩ := h'
  exact ⟨p.substP q,fun i => by rw [Poly.subst_eval];exact Nat.le_trans (f i) (p.mono (g i))⟩

def PT (n : I → Nat) (x y : I → Expr) : Prop :=
  ∃ (code : Code) (p : Poly), ∀ i, ∃ c, Trans code (x i) (y i) c ∧
    weight (x i)+weight (y i)+c ≤ p.atN (n i)

theorem PT.domain (h : PT n x y) : Bounded n (fun i => weight (x i)) := by
  obtain ⟨_,p,h⟩ := h
  exact ⟨p,fun i => by obtain ⟨_,_,b⟩ := h i;dsimp only;omega⟩

theorem PT.range (h : PT n x y) : Bounded n (fun i => weight (y i)) := by
  obtain ⟨_,p,h⟩ := h
  exact ⟨p,fun i => by obtain ⟨_,_,b⟩ := h i;dsimp only;omega⟩

theorem PT.reindex (h : PT n x y) (f : J → I) :
    PT (fun j => n (f j)) (fun j => x (f j)) (fun j => y (f j)) := by
  obtain ⟨c,p,h⟩ := h
  exact ⟨c,p,fun j => h (f j)⟩

theorem PT.scale (h : PT a x y) (h' : Bounded n a) : PT n x y := by
  obtain ⟨c,p,f⟩ := h
  obtain ⟨q,g⟩ := h'
  refine ⟨c,p.substP q, fun i => ?_⟩
  obtain ⟨cost,ok,bd⟩ := f i
  exact ⟨cost,ok,by rw [Poly.subst_eval];exact Nat.le_trans bd (p.mono (g i))⟩

theorem PT.same (h : PT n x y) (e : ∀ i, y i=z i) : PT n x z := by
  rw [←funext e];exact h

theorem PT.id (h : Bounded n (fun i => weight (x i))) : PT n x x := by
  obtain ⟨p,h⟩ := h
  refine ⟨.skip,p+p,fun i => ⟨0,fun _ _ _ _ _ => .skip _,?_⟩⟩
  rw [Nat.add_zero];exact Nat.add_le_add (h i) (h i)

theorem PT.const (h : Bounded n (fun i => weight (x i))) (v : Expr) :
    PT n x (fun _ => v) := by
  obtain ⟨p,h⟩ := h
  refine ⟨constant v,11*p+.const (2*weight v+5),fun i => ⟨_,trans_const (x i) v,?_⟩⟩
  change _ ≤ 11*p.atN (n i)+(2*weight v+5)
  have m := h i;have := ticks_le .drop (x i);dsimp only at m ⊢;omega

theorem PT.seq (h : PT n x y) (g : PT n y z) : PT n x z := by
  obtain ⟨d,p,h⟩ := h
  obtain ⟨f,q,g⟩ := g
  refine ⟨.seq d f,p+q,fun i => ?_⟩
  obtain ⟨c,t,u⟩ := h i
  obtain ⟨e,r,v⟩ := g i
  refine ⟨_,t.seq r,?_⟩
  change _ ≤ p.atN (n i)+q.atN (n i)
  omega

theorem PT.pair (h : PT n x y) (g : PT n x z) :
    PT n x (fun i => .node (y i) (z i)) := by
  obtain ⟨d,p,h⟩ := h
  obtain ⟨f,q,g⟩ := g
  refine ⟨fork d f,21*p+q+12,fun i => ?_⟩
  obtain ⟨c,t,u⟩ := h i
  obtain ⟨e,r,v⟩ := g i
  refine ⟨_,t.forked r,?_⟩
  change _ ≤ 21*p.atN (n i)+q.atN (n i)+12
  have := ticks_le .main (x i);have := ticks_le .both (x i)
  rw [weight_node];omega

theorem PT.fst (h : PT n x (fun i => .node (y i) (z i))) : PT n x y := by
  apply h.seq
  obtain ⟨p,g⟩ := h.range
  refine ⟨left,22*p+16,fun i => ⟨_,trans_left (y i) (z i),?_⟩⟩
  change _ ≤ 22*p.atN (n i)+16
  have m := g i
  have := ticks_le .main (y i);have := ticks_le .park (y i);have := ticks_le .drop (z i)
  simp only [weight_node] at m ⊢;omega

theorem PT.snd (h : PT n x (fun i => .node (y i) (z i))) : PT n x z := by
  apply h.seq
  obtain ⟨p,g⟩ := h.range
  refine ⟨right,12*p+6,fun i => ⟨_,trans_right (y i) (z i),?_⟩⟩
  change _ ≤ 12*p.atN (n i)+6
  have m := g i
  have := ticks_le .drop (y i)
  simp only [weight_node] at m ⊢;omega
end OnlineRTSP.Stack
