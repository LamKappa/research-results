import Steiner.Sets
import Steiner.GraphTime

namespace KSum.BT

open BTree Table

variable {A B T : Type} [Enc A] [Enc B] [Enc T]

structure Binary (T A B : Type) [Enc T] [Enc A] [Enc B] where
  leaf : A → T
  join : B → T → T → T
  reprLeaf : ∀ a, put (leaf a) = .pair (put a) .nil
  reprJoin : ∀ b l r, put (join b l r) = .pair (put b) (.pair (put l) (put r))
  cases : ∀ t, (∃ a, t = leaf a) ∨ (∃ b l r, t = join b l r)

namespace Binary
theorem widthLeaf (w : Binary T A B) (a) :
    size (w.leaf a) = 2 + size a + 2 := by
  simp only [size,reprLeaf,D.width_pair,D.width_nil]

theorem widthJoin (w : Binary T A B) (b l r) :
    size (w.join b l r) = 2 + size b + (2 + size l + size r) := by
  simp only [size,reprJoin,D.width_pair]

def shapeEnc : Shape A → D
  | .leaf a => .pair (put a) .nil
  | .join a l r => .pair (put a) (.pair (shapeEnc l) (shapeEnc r))

instance : Enc (Shape A) where
  put := shapeEnc
  inj := by
    intro t
    induction t with
    | leaf a =>
      intro y; cases y with
      | leaf b => intro h; exact congrArg Shape.leaf (Enc.inj (D.pair.inj h).1)
      | join => simp [shapeEnc]
    | join a l r hl hr =>
      intro y; cases y with
      | leaf => simp [shapeEnc]
      | join b l' r' =>
        intro h
        obtain ⟨e,f⟩ := D.pair.inj h
        rw [Enc.inj e,hl (D.pair.inj f).1,hr (D.pair.inj f).2]

def shapes (A : Type) [Enc A] : Binary (Shape A) A A where
  leaf := .leaf
  join := .join
  reprLeaf _ := rfl
  reprJoin _ _ _ := rfl
  cases t := by cases t <;> simp

def patEnc : Pattern A → D
  | .leaf a => .pair (put a) .nil
  | .join l r => .pair .nil (.pair (patEnc l) (patEnc r))

instance : Enc (Pattern A) where
  put := patEnc
  inj := by
    intro t
    induction t with
    | leaf a =>
      intro y; cases y with
      | leaf b => intro h; exact congrArg Pattern.leaf (Enc.inj (D.pair.inj h).1)
      | join => simp [patEnc]
    | join l r hl hr =>
      intro y; cases y with
      | leaf => simp [patEnc]
      | join l' r' =>
        intro h
        have f := (D.pair.inj h).2
        rw [hl (D.pair.inj f).1,hr (D.pair.inj f).2]

def pats (A : Type) [Enc A] : Binary (Pattern A) A Unit where
  leaf := .leaf
  join _ := .join
  reprLeaf _ := rfl
  reprJoin _ _ _ := rfl
  cases t := by cases t <;> simp

@[simp] theorem size_shape_leaf (a : A) : size (Shape.leaf a) = 2 + size a + 2 :=
  (shapes A).widthLeaf a
@[simp] theorem size_shape_join (a : A) (l r : Shape A) :
    size (Shape.join a l r) = 2 + size a + (2 + size l + size r) :=
  (shapes A).widthJoin a l r
@[simp] theorem size_pat_leaf (a : A) : size (Pattern.leaf a) = 2 + size a + 2 :=
  (pats A).widthLeaf a
@[simp] theorem size_pat_join (l r : Pattern A) :
    size (Pattern.join l r) = 4 + (2 + size l + size r) :=
  (pats A).widthJoin () l r

theorem shape_root (t : Shape A) : (put t).head = put t.root := by cases t <;> rfl

theorem shape_bytes (v : ℕ) (h : ∀ x : A, size x ≤ v) (t : Shape A) :
    size t + (4+v) ≤ 2^t.height * (2*(4+v)) := by
  induction t with
  | leaf a =>
    have := h a
    simp only [size_shape_leaf,Shape.height,pow_zero,one_mul]; omega
  | join a l r hl hr =>
    have hv := h a
    have hl' := hl.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (le_max_left l.height r.height)))
    have hr' := hr.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (le_max_right l.height r.height)))
    rw [size_shape_join,Shape.height,pow_add,pow_one,mul_assoc]; omega

theorem pat_bytes (v : ℕ) (p : Pattern A) (h : ∀ x ∈ p.labels, size x ≤ v) :
    size p + 6 ≤ 2^p.height * (10+v) := by
  induction p with
  | leaf a =>
    have := h a List.mem_cons_self
    simp only [size_pat_leaf,Pattern.height,pow_zero,one_mul]; omega
  | join l r hl hr =>
    have hl' := (hl (fun x hx => h x (List.mem_append_left _ hx))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le_max_left l.height r.height)))
    have hr' := (hr (fun x hx => h x (List.mem_append_right _ hx))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le_max_right l.height r.height)))
    rw [size_pat_join,Pattern.height,pow_succ,mul_comm _ 2,mul_assoc]; omega

end Binary

namespace Fast
variable {Γ : Scope} {X Y Z : Γ.I → Type}
    [∀ i, Enc (X i)] [∀ i, Enc (Y i)] [∀ i, Enc (Z i)]

theorem binaryLeaf (w : ∀ i, Binary (X i) (Y i) (Z i))
    {a : ∀ i, Y i} (h : Fast Γ a) : Fast Γ (fun i => (w i).leaf (a i)) :=
  (h.raw.both (Raw.const .nil)).congr fun _ => (Binary.reprLeaf ..).symm

theorem binaryJoin (w : ∀ i, Binary (X i) (Y i) (Z i))
    {b : ∀ i, Z i} {l r : ∀ i, X i} (h : Fast Γ b) (hl : Fast Γ l) (hr : Fast Γ r) :
    Fast Γ (fun i => (w i).join (b i) (l i) (r i)) :=
  (h.pair (hl.pair hr)).of_put fun _ => (Binary.reprJoin ..).symm

theorem shapeLeaf {a : ∀ i, X i} (ha : Fast Γ a) :
    Fast Γ (fun i => Shape.leaf (a i)) := binaryLeaf (fun i => Binary.shapes (X i)) ha

theorem shapeJoin {a : ∀ i, X i} {l r : ∀ i, Shape (X i)}
    (ha : Fast Γ a) (hl : Fast Γ l) (hr : Fast Γ r) :
    Fast Γ (fun i => Shape.join (a i) (l i) (r i)) :=
  binaryJoin (fun i => Binary.shapes (X i)) ha hl hr

theorem shapeRoot {t : ∀ i, Shape (X i)} (h : Fast Γ t) :
    Fast Γ (fun i => (t i).root) := h.apply_op .fst fun _ => Binary.shape_root _

theorem patLeaf {a : ∀ i, X i} (ha : Fast Γ a) :
    Fast Γ (fun i => Pattern.leaf (a i)) := binaryLeaf (fun i => Binary.pats (X i)) ha

theorem patJoin {l r : ∀ i, Pattern (X i)} (hl : Fast Γ l) (hr : Fast Γ r) :
    Fast Γ (fun i => Pattern.join (l i) (r i)) :=
  binaryJoin (fun i => Binary.pats (X i)) (const ()) hl hr

end Fast

end KSum.BT

namespace KSum.BT

namespace Binary
variable {A B T C : Type} [Enc A] [Enc B] [Enc T] [Enc C]

def unitTime (env : D) (m gas : ℕ) := 3 + env.width + 2*m + gas

theorem postCost (w : Binary T A B) (p q : Code) (env : D) (f : T → C)
    (Q : T → Prop) (m gas : ℕ)
    (closed : ∀ b l r, Q (w.join b l r) → Q l ∧ Q r)
    (hsize : ∀ x, Q x → size x ≤ m ∧ size (f x) ≤ m)
    (hleaf : ∀ a, Q (w.leaf a) →
      let y := p.run (.pair env (put a))
      y.1 = put (f (w.leaf a)) ∧ y.2 ≤ gas)
    (hjoin : ∀ b l r, Q (w.join b l r) →
      let y := q.run (.pair env (.pair (put b) (.pair (put (f l)) (put (f r)))))
      y.1 = put (f (w.join b l r)) ∧ y.2 ≤ gas)
    (t : T) (ht : Q t) :
    let y := Code.post p.run q.run env (put t)
    y.1 = put (f t) ∧ y.2 ≤ size t * unitTime env m gas := by
  let c := unitTime env m gas
  have localFee (x : T) (hx : Q x) :
      gas + (1 + (D.pair env (put x)).width + (put (f x)).width) ≤ c := by
    obtain ⟨h,k⟩ := hsize x hx
    change gas + (1+(2+env.width+size x)+size (f x)) ≤ 3+env.width+2*m+gas
    omega
  induction t using (measure (fun t : T => size t)).wf.induction with
  | h t ih =>
    rcases w.cases t with ⟨a,rfl⟩|⟨b,l,r,rfl⟩
    · obtain ⟨he,hb⟩ := hleaf a ht
      have h := localFee _ ht
      rw [reprLeaf] at h
      simp only [reprLeaf,Code.post,D.head,Code.pass,he]
      refine ⟨trivial, (Nat.add_le_add_right hb _).trans (h.trans ?_)⟩
      exact Nat.le_mul_of_pos_left c (by rw [widthLeaf]; omega)
    · obtain ⟨hl,hr⟩ := closed _ _ _ ht
      obtain ⟨el,cl⟩ := ih l (show size l < size (w.join b l r) by rw [widthJoin]; omega) hl
      obtain ⟨er,cr⟩ := ih r (show size r < size (w.join b l r) by rw [widthJoin]; omega) hr
      obtain ⟨he,hb⟩ := hjoin b l r ht
      have h := localFee _ ht
      rw [reprJoin] at h
      simp only [reprJoin,Code.post,Code.pass,el,er,he]
      refine ⟨trivial,?_⟩
      rw [Nat.add_assoc _ (q.run _).2]
      refine (Nat.add_le_add (Nat.add_le_add cl cr) ((Nat.add_le_add_right hb _).trans h)).trans ?_
      change size l * c + size r * c + c ≤ size (w.join b l r) * c
      rw [← add_mul,← Nat.succ_mul,widthJoin]
      exact Nat.mul_le_mul_right _ (by omega)

end Binary

namespace Fast
variable {Γ : Scope} {T A B C : Γ.I → Type}
    [∀ i, Enc (T i)] [∀ i, Enc (A i)] [∀ i, Enc (B i)] [∀ i, Enc (C i)]

def PostSpace (Γ : Scope) {T C : Γ.I → Type} [∀ i, Enc (T i)] [∀ i, Enc (C i)]
    (Q : ∀ i, T i → Prop) (f : ∀ i, T i → C i) :=
  ∃ m, Small Γ m ∧ ∀ i t, Q i t → size t ≤ m i ∧ size (f i t) ≤ m i

theorem descend (w : ∀ i, Binary (T i) (A i) (B i)) {t : ∀ i, T i} (ht : Fast Γ t)
    (Q : ∀ i, T i → Prop) (f : ∀ i, T i → C i)
    (root : ∀ i, Q i (t i))
    (closed : ∀ i b l r, Q i ((w i).join b l r) → Q i l ∧ Q i r)
    (space : PostSpace Γ Q f)
    (leaf : ∀ {Δ : Scope} (u : Sub Δ Γ) (a : ∀ i, A (u i)),
      Fast Δ a → (∀ i, Q (u i) ((w (u i)).leaf (a i))) →
      Fast Δ (fun i => f (u i) ((w (u i)).leaf (a i))))
    (join : ∀ {Δ : Scope} (u : Sub Δ Γ) (b : ∀ i, B (u i)) (l r : ∀ i, T (u i)),
      Fast Δ b → Fast Δ (fun i => f (u i) (l i)) → Fast Δ (fun i => f (u i) (r i)) →
      (∀ i, Q (u i) ((w (u i)).join (b i) (l i) (r i))) →
      Fast Δ (fun i => f (u i) ((w (u i)).join (b i) (l i) (r i)))) :
    Fast Γ (fun i => f i (t i)) := by
  obtain ⟨m,sm,hm⟩ := space
  let L := Σ i : Γ.I, {a : A i // Q i ((w i).leaf a)}
  let atL := fun z : L => z.1
  let a : ∀ z : L, A (atL z) := fun z => z.2.1
  let Δ : Scope := {
    I := L
    n := fun z => Γ.n (atL z)
    input := fun z => .pair (Γ.input (atL z)) (put (a z))
    space := by
      have base : Poly (fun z => Γ.n (atL z)) (fun z => Γ.n (atL z)) := Poly.base
      have ls := (sm.lift atL base).mono (g := fun z => size (a z)) (fun z => by
        have h := (hm (atL z) ((w (atL z)).leaf (a z)) z.2.2).1
        rw [Binary.widthLeaf] at h; omega)
      exact ((Poly.const 2).add (Γ.space.lift atL base)).add ls }
  let u : Sub Δ Γ := ⟨atL,Poly.base,(Raw.input Δ).atom .fst⟩
  have fa : Fast Δ a := (Raw.input Δ).atom .snd
  obtain ⟨p,hp,d,dp⟩ := leaf u a fa (fun z => z.2.2)
  let R := Σ i : Γ.I, {z : B i × T i × T i // Q i ((w i).join z.1 z.2.1 z.2.2)}
  let atR := fun z : R => z.1
  let b : ∀ z : R, B (atR z) := fun z => z.2.1.1
  let l : ∀ z : R, T (atR z) := fun z => z.2.1.2.1
  let r : ∀ z : R, T (atR z) := fun z => z.2.1.2.2
  let Θ : Scope := {
    I := R
    n := fun z => Γ.n (atR z)
    input := fun z => .pair (Γ.input (atR z)) (.pair (put (b z))
      (.pair (put (f (atR z) (l z))) (put (f (atR z) (r z)))))
    space := by
      have base : Poly (fun z => Γ.n (atR z)) (fun z => Γ.n (atR z)) := Poly.base
      have rm := sm.lift atR base
      have bs := rm.mono (g := fun z => size (b z)) (fun z => by
        have h := (hm (atR z) ((w (atR z)).join (b z) (l z) (r z)) z.2.2).1
        rw [Binary.widthJoin] at h; omega)
      have ls := rm.mono (g := fun z => size (f (atR z) (l z))) (fun z =>
        (hm (atR z) (l z) (closed _ (b z) (l z) (r z) z.2.2).1).2)
      have rs := rm.mono (g := fun z => size (f (atR z) (r z))) (fun z =>
        (hm (atR z) (r z) (closed _ (b z) (l z) (r z) z.2.2).2).2)
      exact ((Poly.const 2).add (Γ.space.lift atR base)).add
        (((Poly.const 2).add bs).add (((Poly.const 2).add ls).add rs)) }
  let v : Sub Θ Γ := ⟨atR,Poly.base,(Raw.input Θ).atom .fst⟩
  have fb : Fast Θ b := ((Raw.input Θ).atom .snd).atom .fst
  have fl : Fast Θ (fun z => f (atR z) (l z)) :=
    (((Raw.input Θ).atom .snd).atom .snd).atom .fst
  have fr : Fast Θ (fun z => f (atR z) (r z)) :=
    (((Raw.input Θ).atom .snd).atom .snd).atom .snd
  obtain ⟨q,hq,e,dq⟩ := join v b l r fb fl fr (fun z => z.2.2)
  let gas := fun i => (Γ.n i+2)^d + (Γ.n i+2)^e
  have sg : Small Γ gas := ((Poly.base.plus 2).pow d).add ((Poly.base.plus 2).pow e)
  have sc := (((Poly.const 3).add Γ.space).add (sm.scale 2)).add sg
  have he (i) := Binary.postCost (w i) p q (Γ.input i) (f i) (Q i) (m i) (gas i)
    (closed i) (hm i)
    (fun x h => ⟨hp ⟨i,x,h⟩,(dp ⟨i,x,h⟩).trans (Nat.le_add_right _ _)⟩)
    (fun y x z h => ⟨hq ⟨i,(y,x,z),h⟩,(dq ⟨i,(y,x,z),h⟩).trans (Nat.le_add_left _ _)⟩)
    (t i) (root i)
  have src := (Raw.input Γ).both ht.raw
  refine src.invoke (.descend p q) (fun i => (he i).1) ?_
  refine ((ht.space.mul sc).add (((Poly.const 1).add src.space).add sm)).mono fun i => ?_
  obtain ⟨eq,hc⟩ := he i
  exact Nat.add_le_add hc (Nat.add_le_add_left
    ((congrArg D.width eq).le.trans (hm i (t i) (root i)).2) _)

theorem postorder (w : ∀ i, Binary (T i) (A i) (B i)) {t : ∀ i, T i} (ht : Fast Γ t)
    (Q : ∀ i, T i → Prop) (f : ∀ i, T i → C i)
    (root : ∀ i, Q i (t i))
    (closed : ∀ i b l r, Q i ((w i).join b l r) → Q i l ∧ Q i r)
    (space : ∃ m, Small Γ m ∧ ∀ i x, Q i x → size (f i x) ≤ m i)
    (leaf : ∀ {Δ : Scope} (u : Sub Δ Γ) (a : ∀ i, A (u i)),
      Fast Δ a → (∀ i, Q (u i) ((w (u i)).leaf (a i))) →
      Fast Δ (fun i => f (u i) ((w (u i)).leaf (a i))))
    (join : ∀ {Δ : Scope} (u : Sub Δ Γ) (b : ∀ i, B (u i)) (l r : ∀ i, T (u i)),
      Fast Δ b → Fast Δ l → Fast Δ r →
      Fast Δ (fun i => f (u i) (l i)) → Fast Δ (fun i => f (u i) (r i)) →
      (∀ i, Q (u i) ((w (u i)).join (b i) (l i) (r i))) →
      Fast Δ (fun i => f (u i) ((w (u i)).join (b i) (l i) (r i)))) :
    Fast Γ (fun i => f i (t i)) := by
  let Q' := fun i (x : T i) => Q i x ∧ size x ≤ size (t i)
  let g := fun i (x : T i) => (x,f i x)
  suffices h : Fast Γ (fun i => g i (t i)) from h.snd
  refine descend w ht Q' g (fun i => ⟨root i,le_rfl⟩) ?_ ?_ ?_ ?_
  · intro i b l r h
    obtain ⟨q,s⟩ := h
    rw [Binary.widthJoin] at s
    exact ⟨⟨(closed _ _ _ _ q).1,by omega⟩,⟨(closed _ _ _ _ q).2,by omega⟩⟩
  · obtain ⟨m,sm,hm⟩ := space
    refine ⟨_,((Poly.const 2).add ht.space).add sm,fun i x h => ?_⟩
    have hs := hm i x h.1
    have he := h.2
    simp only [g,size_pair]
    constructor <;> omega
  · intro Δ u a ha q
    exact (binaryLeaf (fun i => w (u i)) ha).pair (leaf u a ha (fun i => (q i).1))
  · intro Δ u b l r hb hl hr q
    exact (binaryJoin (fun i => w (u i)) hb hl.fst hr.fst).pair
      (join u b l r hb hl.fst hr.fst hl.snd hr.snd (fun i => (q i).1))

end Fast
end KSum.BT

namespace KSum.BT
open Anchor BTree

section
variable {V E : Type} [Fintype V] [Enc V] [Enc E]

def fields (x : Branch V E) := (x.links, x.paths, x.key, x.trail)

instance : Enc (Branch V E) where
  put x := put (fields x)
  inj := by
    intro x y eq
    have h := Enc.inj eq
    cases x; cases y
    simp only [fields,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    rfl

theorem size_branch (x : Branch V E) :
    size x = 2 + size x.links + (2 + size x.paths + (2 + size x.key + size x.trail)) :=
  rfl
end

namespace Fast
variable {Γ : Scope} {V E : Γ.I → Type}
    [∀ i, Fintype (V i)] [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    {x y : ∀ i, Branch (V i) (E i)}

theorem branchArgs (h : Fast Γ x) : Fast Γ (fun i => fields (x i)) :=
  h.of_put fun _ => rfl

theorem links (h : Fast Γ x) : Fast Γ (fun i => (x i).links) := h.branchArgs.fst

theorem paths (h : Fast Γ x) : Fast Γ (fun i => (x i).paths) := h.branchArgs.snd.fst

theorem key (h : Fast Γ x) : Fast Γ (fun i => (x i).key) := h.branchArgs.snd.snd.fst

theorem trail (h : Fast Γ x) : Fast Γ (fun i => (x i).trail) := h.branchArgs.snd.snd.snd

theorem makeBranch (hl : Fast Γ (fun i => (x i).links))
    (hp : Fast Γ (fun i => (x i).paths)) (hk : Fast Γ (fun i => (x i).key))
    (ht : Fast Γ (fun i => (x i).trail)) : Fast Γ x :=
  (hl.pair (hp.pair (hk.pair ht))).of_put fun _ => rfl

theorem prepend {p : ∀ i, List (E i)} (h : Fast Γ x) (hp : Fast Γ p) :
    Fast Γ (fun i => Anchor.prepend (x i) (p i)) :=
  makeBranch h.links h.paths h.key (hp.reverse.append h.trail)

variable [∀ i, DecidableEq (V i)]

theorem anchorLeaf {a : ∀ i, V i} (h : Fast Γ a)
    (dom : Fast Γ (fun i => (Finset.univ : Finset (V i)))) :
    Fast Γ (fun i => Anchor.leaf (E := E i) (a i)) := by
  apply makeBranch Fast.nil _ h Fast.nil
  exact (dom.domProd dom).tabulate (fun _ _ => []) fun _ _ _ => Fast.nil

theorem anchorCombine (dom : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (d : Bool) (h : Fast Γ x) (k : Fast Γ y) :
    Fast Γ (fun i => Anchor.combine d (x i) (y i)) := by
  have pair := h.key.pair k.key
  refine makeBranch (pair.cons (h.links.append k.links)) ?_
    ((const d).cond h.key k.key) ((const d).cond h.trail k.trail)
  refine (dom.domProd dom).tabulate (fun i => (Anchor.combine d (x i) (y i)).paths) ?_
  intro Δ u j hj
  exact Fast.ite (hj.eq (pair.via u)) ((h.trail.reverse.append k.trail).via u)
    (Fast.ite ((h.links.via u).mem hj) ((h.paths.via u).lookup hj) ((k.paths.via u).lookup hj))

theorem anchorChoices (dom : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    {p q : ∀ i, List (E i)} {l r : ∀ i, List (Branch (V i) (E i))}
    (hp : Fast Γ p) (hq : Fast Γ q) (hl : Fast Γ l) (hr : Fast Γ r) :
    Fast Γ (fun i => Anchor.choices (p i) (q i) (l i) (r i)) := by
  unfold Anchor.choices
  apply hl.flatMap
  intro Δ u a ha _
  apply (hr.via u).flatMap
  intro Θ v b hb _
  let w := u.comp v
  have comb := fun t => anchorCombine (dom.via w) t
    ((ha.via v).prepend (hp.via w)) (hb.prepend (hq.via w))
  exact (comb true).cons (comb false).singleton
end Fast
end KSum.BT

namespace KSum.BT

def Height (Γ : Scope) (h : Γ.I → ℕ) := Small Γ (fun i => 2^(2^(h i)))

namespace Height
variable {Γ Δ : Scope} {h : Γ.I → ℕ}

theorem constant (k : ℕ) : Height Γ (fun _ => k) := Poly.const _

theorem via (hh : Height Γ h) (u : Sub Δ Γ) : Height Δ (fun i => h (u i)) :=
  Poly.down hh u

theorem trees (hh : Height Γ h) : Small Γ (fun i => 2^(2^(h i))) := hh

theorem leaves (hh : Height Γ h) : Small Γ (fun i => 2^(h i)) :=
  hh.trees.mono fun _ => Nat.lt_two_pow_self.le

theorem levels (hh : Height Γ h) : Small Γ h :=
  hh.leaves.mono fun _ => Nat.lt_two_pow_self.le

theorem succ (hh : Height Γ h) : Height Γ (fun i => h i+1) :=
  (hh.trees.pow 2).mono fun i => by rw [pow_succ 2 (h i),pow_mul]

end Height

namespace AnchorSpace
open Anchor BTree

variable {V E : Type} [DecidableEq V] {G : Network V E} {es : List E} {c : E → ℚ}
    {s : Branch V E} {t : Shape V}

theorem trail (ht : s ∈ Anchor.enumerate G es c t) : s.trail.length ≤ t.height*es.length := by
  induction t generalizing s with
  | leaf a =>
    rw [List.mem_singleton.mp ht]; exact Nat.zero_le _
  | join a l r hl hr =>
    rw [Anchor.enumerate] at ht
    split at ht
    · rename_i p A q B e f
      obtain ⟨x,hx,hx'⟩ := List.mem_flatMap.mp ht
      obtain ⟨y,hy,hy'⟩ := List.mem_flatMap.mp hx'
      have hA : A.length ≤ es.length := (Distance.shortest_walk e).2.2.1
      have hB : B.length ≤ es.length := (Distance.shortest_walk f).2.2.1
      have hL := (hl hx).trans (Nat.mul_le_mul_right es.length (le_max_left l.height r.height))
      have hR := (hr hy).trans (Nat.mul_le_mul_right es.length (le_max_right l.height r.height))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy'
      rcases hy' with rfl|rfl <;>
        simp only [combine,prepend,ite_true,Bool.false_eq_true,ite_false,List.length_append,
          List.length_reverse,Shape.height,add_mul,one_mul] <;> omega
    · contradiction

def bound (h v w e m : ℕ) :=
  let links := 2^h * (2+w) + 2
  let route := (2*(h*m)) * (2+e) + 2
  let fn := w * (2+(2+w+route)) + 2
  2 + links + (2 + fn + (2 + v + route))

theorem bound_poly {Γ : Scope} {h v w e m : Γ.I → ℕ} (hh : Height Γ h)
    (hv : Small Γ v) (hw : Small Γ w) (he : Small Γ e) (hm : Small Γ m) :
    Small Γ (fun i => bound (h i) (v i) (w i) (e i) (m i)) := by
  have links := (hh.leaves.mul ((Poly.const 2).add hw)).plus 2
  have route := (((hh.levels.mul hm).scale 2).mul ((Poly.const 2).add he)).plus 2
  have fn := (hw.mul ((Poly.const 2).add (((Poly.const 2).add hw).add route))).plus 2
  exact ((Poly.const 2).add links).add
    (((Poly.const 2).add fn).add (((Poly.const 2).add hv).add route))

variable [Fintype V] [Enc V] [Fintype E] [Enc E] {h : ℕ}

theorem entry_size (hh : t.height ≤ h) (ht : s ∈ Anchor.enumerate G es c t) :
    size s ≤ bound h (size (Finset.univ : Finset V)) (size (Finset.univ : Finset (V×V)))
      (size (Finset.univ : Finset E)) es.length := by
  have hm : (s.links,s.paths) ∈ Anchor.generate G es c t :=
    List.mem_map_of_mem ht
  obtain ⟨hl,hp⟩ := Anchor.generate_size hm
  have ll : s.links.length ≤ 2^h := (Nat.le_succ s.links.length).trans
    (hl.trans (Nat.pow_le_pow_right (by decide) hh))
  have links := (size_list s.links (size (Finset.univ : Finset (V×V)))
    (fun x _ => size_univ x)).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ll) _)
  have route (p : List E) (he : p.length ≤ 2*(h*es.length)) :=
    (size_list p (size (Finset.univ : Finset E)) (fun x _ => size_univ x)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _)
  have ll' := Nat.mul_le_mul_right es.length hh
  have tbl := size_function s.paths _ (fun j => route _ ((hp j).trans (Nat.mul_le_mul_left _ ll')))
  have tr := route s.trail ((trail ht).trans (ll'.trans (Nat.le_mul_of_pos_left _ (by decide))))
  rw [size_branch]
  exact Nat.add_le_add (Nat.add_le_add_left links _)
    (Nat.add_le_add (Nat.add_le_add_left tbl _) (Nat.add_le_add (Nat.add_le_add_left (size_univ _) _) tr))

end AnchorSpace
end KSum.BT

namespace KSum.BT.GraphData
open Anchor BTree
variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, DecidableEq (V i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ} {es : ∀ i, List (E i)}
    {t : ∀ i, Shape (V i)} {h : Γ.I → ℕ}

theorem anchorTable (g : GraphData Γ G c)
    (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (de : Fast Γ (fun i => (Finset.univ : Finset (E i))))
    (hs : Fast Γ es) (ht : Fast Γ t) (sh : Height Γ h) (hh : ∀ i, (t i).height ≤ h i) :
    Fast Γ (fun i => Anchor.enumerate (G i) (es i) (c i) (t i)) := by
  refine Fast.postorder (fun i => Binary.shapes (V i)) ht
    (fun i a => a.height ≤ h i) (fun i => Anchor.enumerate (G i) (es i) (c i)) hh ?_ ?_ ?_ ?_
  · intro i b l r q
    change 1 + max l.height r.height ≤ h i at q
    constructor <;> omega
  · have sm := AnchorSpace.bound_poly sh dv.space (dv.domProd dv).space de.space hs.listLength
    refine ⟨_,(sh.trees.mul ((Poly.const 2).add sm)).plus 2,?_⟩
    intro i x hx
    have hl := Anchor.generate_length (G i) (es i) (c i) x
    rw [Anchor.generate,List.length_map] at hl
    have ll := hl.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hx)))
    exact (size_list _ _ (fun _ hs => AnchorSpace.entry_size hx hs)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ ll) _)
  · intro Δ u a ha _
    exact (ha.anchorLeaf (dv.via u)).singleton
  · intro Δ u a l r ha hl hr fl fr _
    change Fast Δ (fun i => Anchor.enumerate (G (u i)) (es (u i)) (c (u i))
      (Shape.join (a i) (l i) (r i)))
    have pl := (g.via u).shortest (hs.via u) ha hl.shapeRoot
    have pr := (g.via u).shortest (hs.via u) ha hr.shapeRoot
    apply pl.optionCases
    · intro Θ v h
      exact (Fast.nil (A := fun i => Branch (V (u (v i))) (E (u (v i))))).congr
        (fun i => by rw [Anchor.enumerate,h i])
    · intro Θ v p hp e
      apply (pr.via v).optionCases
      · intro Λ w k
        exact (Fast.nil (A := fun i => Branch (V (u (v (w i)))) (E (u (v (w i)))))).congr
          (fun i => by rw [Anchor.enumerate,e (w i),k i])
      · intro Λ w q hq k
        exact (Fast.anchorChoices (dv.via (u.comp (v.comp w))) (hp.snd.via w) hq.snd
          (fl.via (v.comp w)) (fr.via (v.comp w))).congr
          (fun i => by rw [Anchor.enumerate,e (w i),k i]; rfl)

theorem generate (g : GraphData Γ G c)
    (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (de : Fast Γ (fun i => (Finset.univ : Finset (E i))))
    (hs : Fast Γ es) (ht : Fast Γ t) (sh : Height Γ h) (hh : ∀ i, (t i).height ≤ h i) :
    Fast Γ (fun i => Anchor.generate (G i) (es i) (c i) (t i)) :=
  (g.anchorTable dv de hs ht sh hh).map (fun _ x => (x.links,x.paths))
    fun _ _ h _ => h.links.pair h.paths

end KSum.BT.GraphData
