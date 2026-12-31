import Steiner.Language

/-!
# A calculus of polynomially many binary stack operations

The word-level rules have no term for a supplied algorithm or an
arbitrary primitive. Substitution requires a computable input view.
The loop body is one program on all rounds, including the final
round. It must emit the decision bit as well as the new state.
-/
namespace KSum.BT.One
abbrev W := List Bool

def esc : W → W
  | [] => [false]
  | b :: t => true :: b :: esc t
def pack (x y : W) : W := esc x ++ y

@[simp] theorem length_esc (x : W) : (esc x).length = 2*x.length+1 := by
  induction x with
  | nil => rfl
  | cons b xs ih => rw [esc,List.length_cons,List.length_cons,ih,List.length_cons]; omega

@[simp] theorem length_pack (x y : W) : (pack x y).length = 2*x.length+1+y.length := by
  simp [pack]

structure World where
  I : Type
  n : I → ℕ
  x : I → W
  space : Poly n (fun i => (x i).length)

abbrev Fits (Γ : World) (s : Γ.I → ℕ) := Poly Γ.n s
abbrev Short (Γ : World) (f : Γ.I → W) := Fits Γ (fun i => (f i).length)

abbrev World.restrict (Γ : World) (p : Γ.I → Prop) : World where
  I := Subtype p
  n i := Γ.n i
  x i := Γ.x i
  space := Γ.space.lift Subtype.val Poly.base

abbrev Rounds (Γ : World) (n : Γ.I → ℕ) := Σ i : Γ.I, Fin (n i+1)

abbrev rounds (Γ : World) (n : Γ.I → ℕ) (w : ∀ _ : Γ.I, ℕ → W)
    (sz : Poly (fun s : Rounds Γ n => Γ.n s.1) (fun s => (w s.1 s.2).length)) : World where
  I := Rounds Γ n
  n s := Γ.n s.1
  x s := w s.1 s.2
  space := sz

def answer (n : ℕ) (w : ℕ → W) (j : ℕ) :=
  if j < n then true :: w (j+1) else false :: w j

inductive Works : (Γ : World) → (Γ.I → W) → Prop where
  | input (Γ) : Works Γ Γ.x
  | const {Γ} (x : W) : Works Γ (fun _ => x)
  | plug {Γ Δ : World} {x} (h : Works Γ x) (u : Δ.I → Γ.I)
      (bound : Fits Δ (fun i => Γ.n (u i))) (view : Works Δ (fun i => Γ.x (u i))) :
      Works Δ (fun i => x (u i))
  | push {Γ x} (b : Bool) (h : Works Γ x) : Works Γ (fun i => b :: x i)
  | pop {Γ x} (h : Works Γ x) : Works Γ (fun i => (x i).tail)
  | empty {Γ x} (h : Works Γ x) : Works Γ (fun i => [(x i).isEmpty])
  | head {Γ x} (h : Works Γ x) : Works Γ (fun i => [(x i).headD false])
  | rev {Γ x} (h : Works Γ x) : Works Γ (fun i => (x i).reverse)
  | append {Γ x y} (h : Works Γ x) (k : Works Γ y) : Works Γ (fun i => x i ++ y i)
  | pair {Γ x y} (h : Works Γ x) (k : Works Γ y) : Works Γ (fun i => pack (x i) (y i))
  | fst {Γ : World} {x y : Γ.I → W} (h : Works Γ (fun i => pack (x i) (y i))) :
      Works Γ x
  | snd {Γ : World} {x y : Γ.I → W} (h : Works Γ (fun i => pack (x i) (y i))) :
      Works Γ y
  | branch {Γ : World} {p : Γ.I → Prop} [DecidablePred p] {x : Γ.I → W}
      (cond : Works Γ (fun i => [decide (p i)]))
      (yes : Works (Γ.restrict p) (fun i => x i.1))
      (no : Works (Γ.restrict fun i => ¬p i) (fun i => x i.1)) : Works Γ x
  | loop {Γ : World} (n : Γ.I → ℕ) (w : ∀ _ : Γ.I, ℕ → W)
      (sn : Fits Γ n)
      (sz : Poly (fun s : Rounds Γ n => Γ.n s.1) (fun s => (w s.1 s.2).length))
      (start : Works Γ (fun i => w i 0))
      (step : Works (rounds Γ n w sz) (fun s => answer (n s.1) (w s.1) s.2)) :
      Works Γ (fun i => w i (n i))
end KSum.BT.One

namespace KSum.BT.One
variable {Γ Δ Θ : World}

structure View (Δ Γ : World) where
  atI : Δ.I → Γ.I
  bound : Fits Δ (fun i => Γ.n (atI i))
  input : Works Δ (fun i => Γ.x (atI i))

instance : CoeFun (View Δ Γ) (fun _ => Δ.I → Γ.I) := ⟨View.atI⟩

theorem _root_.KSum.BT.Poly.downW {s : Γ.I → ℕ} (h : Fits Γ s) (u : View Δ Γ) :
    Fits Δ (fun i => s (u i)) := h.lift u u.bound

theorem Works.via {x : Γ.I → W} (h : Works Γ x) (u : View Δ Γ) :
    Works Δ (fun i => x (u i)) := h.plug u u.bound u.input

def View.comp (u : View Δ Γ) (v : View Θ Δ) : View Θ Γ :=
  ⟨fun i => u (v i),u.bound.lift v v.bound,u.input.via v⟩

def View.ident (Γ : World) : View Γ Γ := ⟨id,Poly.base,Works.input Γ⟩

def World.on (Γ : World) (p : Γ.I → Prop) : View (Γ.restrict p) Γ :=
  ⟨Subtype.val,Poly.base,Works.input _⟩

namespace Works
variable {x y : Γ.I → W} {b c : Γ.I → Bool}
theorem congr (h : Works Γ x) (e : ∀ i, x i = y i) : Works Γ y := funext e ▸ h

theorem short (h : Works Γ x) : Short Γ x := by
  induction h with
  | input Γ => exact Γ.space
  | const => exact Poly.const _
  | plug _ u b _ ih _ => exact ih.lift u b
  | push _ _ ih => exact ih.plus 1
  | pop _ ih => exact ih.mono (fun _ => by rw [List.length_tail]; omega)
  | empty | head => exact Poly.const 1
  | rev _ ih => exact ih.mono (fun _ => List.length_reverse.le)
  | append _ _ a b => exact (a.add b).mono fun _ => List.length_append.le
  | pair _ _ a b => exact (((a.scale 2).plus 1).add b).mono fun _ => (length_pack ..).le
  | fst _ ih => exact ih.mono fun _ => by rw [length_pack]; omega
  | snd _ ih => exact ih.mono fun _ => by rw [length_pack]; omega
  | branch _ _ _ _ a b => exact Poly.split a b
  | loop n _ _ sz =>
    obtain ⟨d,hd⟩ := sz
    exact ⟨d,fun i => hd ⟨i,n i,Nat.lt_succ_self _⟩⟩

theorem piecewise (p : Γ.I → Prop) [DecidablePred p] (hp : Works Γ (fun i => [decide (p i)]))
    (yes : ∀ {Δ : World} (u : View Δ Γ), (∀ i, p (u i)) → Works Δ (fun i => x (u i)))
    (no : ∀ {Δ : World} (u : View Δ Γ), (∀ i, ¬ p (u i)) → Works Δ (fun i => x (u i))) :
    Works Γ x :=
  branch hp (yes (Γ.on p) (fun i => i.2)) (no (Γ.on fun i => ¬p i) fun i => i.2)

theorem ite {p : Γ.I → Prop} [DecidablePred p]
    (hp : Works Γ (fun i => [decide (p i)])) (hx : Works Γ x) (hy : Works Γ y) :
    Works Γ (fun i => if p i then x i else y i) :=
  piecewise p hp (fun u e => (hx.via u).congr fun i => (ite_eq_left (e i)).symm)
    (fun u e => (hy.via u).congr fun i => (ite_eq_right (e i)).symm)

theorem cond (h : Works Γ (fun i => [b i])) (hx : Works Γ x) (hy : Works Γ y) :
    Works Γ (fun i => if b i then x i else y i) :=
  Works.ite (p := fun i => b i = true) (h.congr fun i => by simp) hx hy

theorem bnot (h : Works Γ (fun i => [b i])) : Works Γ (fun i => [!(b i)]) :=
  (h.cond (const [false]) (const [true])).congr fun i => by cases b i <;> rfl

theorem band (h : Works Γ (fun i => [b i])) (k : Works Γ (fun i => [c i])) :
    Works Γ (fun i => [b i && c i]) :=
  (h.cond k (const [false])).congr fun i => by cases b i <;> rfl

theorem bor (h : Works Γ (fun i => [b i])) (k : Works Γ (fun i => [c i])) :
    Works Γ (fun i => [b i || c i]) :=
  (h.cond (const [true]) k).congr fun i => by cases b i <;> rfl

theorem flipEq (h : Works Γ (fun i => [b i])) (k : Works Γ (fun i => [c i])) :
    Works Γ (fun i => [decide (b i = c i)]) :=
  (h.cond k k.bnot).congr fun i => by cases b i <;> cases c i <;> rfl

theorem cons (h : Works Γ (fun i => [b i])) (k : Works Γ x) :
    Works Γ (fun i => b i :: x i) := h.append k

theorem nilTest (h : Works Γ x) : Works Γ (fun i => [decide (x i = [])]) :=
  h.empty.congr fun i => by cases x i <;> rfl
theorem nonempty (h : Works Γ x) : Works Γ (fun i => [decide (x i ≠ [])]) :=
  h.nilTest.bnot.congr fun i => by cases x i <;> rfl

end Works
end KSum.BT.One

namespace KSum.BT.One.Works
variable {Γ : World}

def Register (Γ : World) (n : Γ.I → ℕ) (w : ∀ _ : Γ.I, ℕ → W) :=
  ∃ m, Fits Γ m ∧ ∀ i j, j ≤ n i → (w i j).length ≤ m i

theorem whileLoop {n : Γ.I → ℕ} (sn : Fits Γ n)
    (w : ∀ _ : Γ.I, ℕ → W)
    (start : Works Γ (fun i => w i 0)) (space : Register Γ n w)
    (step : ∀ {Δ : World} (u : View Δ Γ) (j : Δ.I → ℕ), (∀ i, j i ≤ n (u i)) →
      Works Δ (fun i => w (u i) (j i)) →
      Works Δ (fun i => answer (n (u i)) (w (u i)) (j i))) :
    Works Γ (fun i => w i (n i)) := by
  obtain ⟨m,sm,hm⟩ := space
  let z := fun i j => pack (Γ.x i) (w i j)
  let e := fun x : Rounds Γ n => x.1
  have sz : Poly (fun x : Rounds Γ n => Γ.n x.1) (fun x => (z x.1 x.2).length) := by
    refine ((((Γ.space.scale 2).plus 1).add sm).lift e Poly.base).mono fun x => ?_
    rw [show (z x.1 x.2).length = _ from length_pack ..]
    exact Nat.add_le_add_left (hm x.1 x.2 (Nat.le_of_lt_succ x.2.isLt)) _
  let Δ := rounds Γ n z sz
  let j := fun x : Rounds Γ n => x.2.val
  have hw : Works Δ (fun x => pack (Γ.x (e x)) (w (e x) (j x))) := Works.input Δ
  let u : View Δ Γ := ⟨e,Poly.base,hw.fst⟩
  have h := step u j (fun x => Nat.le_of_lt_succ x.2.isLt) hw.snd
  have a := h.head.cons (hw.fst.pair h.pop)
  have go : Works Δ (fun s => answer (n s.1) (z s.1) s.2) := by
    apply a.congr
    intro s
    change (answer (n s.1) (w s.1) s.2).headD false ::
      pack (Γ.x s.1) (answer (n s.1) (w s.1) s.2).tail = _
    unfold answer; split <;> rfl
  exact Works.snd (Works.loop n z sn sz ((Works.input Γ).pair start) go)

theorem loopBy {n : Γ.I → ℕ} (sn : Fits Γ n) (w : ∀ _ : Γ.I, ℕ → W)
    (start : Works Γ (fun i => w i 0)) (space : Register Γ n w)
    (test : ∀ {Δ : World} (u : View Δ Γ) (j : Δ.I → ℕ), (∀ i, j i ≤ n (u i)) →
      Works Δ (fun i => w (u i) (j i)) →
      Works Δ (fun i => [decide (j i < n (u i))]))
    (step : ∀ {Δ : World} (u : View Δ Γ) (j : Δ.I → ℕ), (∀ i, j i < n (u i)) →
      Works Δ (fun i => w (u i) (j i)) →
      Works Δ (fun i => w (u i) (j i + 1))) :
    Works Γ (fun i => w i (n i)) := by
  refine whileLoop sn w start space ?_
  intro Δ u j hj hw
  refine piecewise _ (test u j hj hw) ?_ ?_
  · intro Θ v a
    exact ((step (u.comp v) (fun i => j (v i)) a (hw.via v)).push true).congr
      fun i => by rw [answer,ite_eq_left (a i)]; rfl
  · intro Θ v a
    exact ((hw.via v).push false).congr fun i => by rw [answer,ite_eq_right (a i)]

end KSum.BT.One.Works

namespace KSum.BT.One.Works
variable {Γ : World} {x : Γ.I → W} {A : Γ.I → Type}

theorem foldl (hx : Works Γ x) (enc : ∀ i, A i → W) (a : ∀ i, A i)
    (f : ∀ i, A i → Bool → A i) (ha : Works Γ (fun i => enc i (a i)))
    (space : ∃ m, Fits Γ m ∧ ∀ i s, s <+: x i → (enc i (s.foldl (f i) (a i))).length ≤ m i)
    (step : ∀ {Δ : World} (u : View Δ Γ) (v : ∀ i, A (u i)) (b : Δ.I → Bool),
      Works Δ (fun i => enc (u i) (v i)) → Works Δ (fun i => [b i]) →
      (∀ i, ∃ s, s ++ [b i] <+: x (u i) ∧ v i = s.foldl (f (u i)) (a (u i))) →
      Works Δ (fun i => enc (u i) (f (u i) (v i) (b i)))) :
    Works Γ (fun i => enc i ((x i).foldl (f i) (a i))) := by
  let state := fun i j => ((x i).take j).foldl (f i) (a i)
  let reg := fun i j => pack ((x i).drop j) (enc i (state i j))
  have space' : Register Γ (fun i => (x i).length) reg := by
    obtain ⟨m,sm,hm⟩ := space
    refine ⟨_,((hx.short.scale 2).plus 1).add sm,fun i j _ => ?_⟩
    dsimp only [reg,state]
    rw [length_pack,List.length_drop]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
      (hm i _ (List.take_prefix _ _))
  suffices h : Works Γ (fun i => reg i (x i).length) from
    h.snd.congr fun i => by simp only [state,List.take_length]
  refine loopBy hx.short reg (hx.pair ha) space' ?_ ?_
  · intro Δ u j _ hw
    refine hw.fst.nonempty.congr fun i => ?_
    simp only [ne_eq,List.drop_eq_nil_iff,not_le]
  · intro Δ u j hj hw
    let b := fun i => (x (u i))[j i]'(hj i)
    have hb : Works Δ (fun i => [b i]) := hw.fst.head.congr fun i => by
      rw [List.drop_eq_getElem_cons (hj i),List.headD_cons]
    have hv := step u (fun i => state (u i) (j i)) b hw.snd hb (fun i =>
      ⟨(x (u i)).take (j i), by simpa only [List.take_succ_eq_append_getElem (hj i)] using
          (List.take_prefix (j i+1) (x (u i))), rfl⟩)
    exact (hw.fst.pop.pair hv).congr fun i => by
      dsimp only [state,reg,b]
      rw [List.tail_drop,List.take_succ_eq_append_getElem (hj i),List.foldl_append]; rfl

theorem foldr (hx : Works Γ x) (enc : ∀ i, A i → W) (a : ∀ i, A i)
    (f : ∀ i, Bool → A i → A i) (ha : Works Γ (fun i => enc i (a i)))
    (space : ∃ m, Fits Γ m ∧ ∀ i s, s <:+ x i → (enc i (s.foldr (f i) (a i))).length ≤ m i)
    (step : ∀ {Δ : World} (u : View Δ Γ) (b : Δ.I → Bool) (v : ∀ i, A (u i)),
      Works Δ (fun i => [b i]) → Works Δ (fun i => enc (u i) (v i)) →
      (∀ i, ∃ s, b i :: s <:+ x (u i) ∧ v i = s.foldr (f (u i)) (a (u i))) →
      Works Δ (fun i => enc (u i) (f (u i) (b i) (v i)))) :
    Works Γ (fun i => enc i ((x i).foldr (f i) (a i))) := by
  simp only [List.foldr_eq_foldl_reverse]
  refine hx.rev.foldl enc a (fun i v b => f i b v) ha ?_ ?_
  · obtain ⟨m,sm,hm⟩ := space
    refine ⟨m,sm,fun i s hs => ?_⟩
    simpa only [List.foldr_eq_foldl_reverse,List.reverse_reverse] using hm i s.reverse (by simpa only [List.reverse_reverse] using hs.reverse)
  · intro Δ u v b hz hb hv
    refine step u b v hb hz ?_
    intro i
    obtain ⟨s,hp,eq⟩ := hv i
    exact ⟨s.reverse,by simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.reverse_reverse] using hp.reverse,by rw [eq,List.foldr_eq_foldl_reverse,List.reverse_reverse]⟩

end KSum.BT.One.Works

namespace KSum.BT.One

namespace Compare
abbrev State := Bool × Bool × W
def enc (s : State) : W := s.1 :: s.2.1 :: s.2.2
def initial (y : W) : State := (true,true,y)

def step (s : State) (b : Bool) : State :=
  if s.1 then
    if s.2.2.isEmpty then (false,false,[])
    else if b = s.2.2.headD false then (true,true,s.2.2.tail)
    else (false,!b,[])
  else s

theorem stays (x : W) (b : Bool) :
    x.foldl step (false,b,[]) = (false,b,[]) := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem le_iff (x y : W) : (x.foldl step (initial y)).2.1 = true ↔ x ≤ y := by
  induction x generalizing y with
  | nil => exact iff_of_true rfl (by cases y with
    | nil => exact le_rfl
    | cons => exact (List.nil_lt_cons ..).le)
  | cons a x ih =>
    rw [List.foldl_cons]
    cases y with
    | nil =>
      change (x.foldl step (false,false,[])).2.1 = true ↔ _
      rw [stays]; simp
    | cons b y =>
      rw [← not_lt,List.cons_lt_cons_iff]
      cases a <;> cases b
      · simpa [step,initial] using ih y
      · change (x.foldl step (false,true,[])).2.1 = true ↔ _
        rw [stays]; simp [Bool.lt_iff]
      · change (x.foldl step (false,false,[])).2.1 = true ↔ _
        rw [stays]; simp [Bool.lt_iff]
      · simpa [step,initial] using ih y

theorem size (x : W) (s : State) : (enc (x.foldl step s)).length ≤ (enc s).length := by
  induction x generalizing s with
  | nil => exact le_rfl
  | cons b l ih =>
    refine (ih _).trans ?_
    simp only [step, enc]
    split_ifs <;> simp only [List.length_cons,List.length_tail,List.length_nil] <;> omega

theorem one {Γ : World} {s : Γ.I → State} {b : Γ.I → Bool}
    (hs : Works Γ (fun i => enc (s i))) (hb : Works Γ (fun i => [b i])) :
    Works Γ (fun i => enc (step (s i) (b i))) := by
  have tail : Works Γ (fun i => (s i).2.2) := hs.pop.pop
  have live : Works Γ (fun i => [(s i).1]) := hs.head
  have eq := hb.flipEq tail.head
  have t := Works.ite eq ((tail.pop.push true).push true) (hb.bnot.push false)
  apply (live.cond (tail.empty.cond (Works.const [false,false]) t) hs).congr
  intro i
  unfold step
  split_ifs <;> rfl

end Compare

namespace Works
variable {Γ : World} {x y : Γ.I → W}

theorem lex (hx : Works Γ x) (hy : Works Γ y) :
    Works Γ (fun i => [decide (x i ≤ y i)]) := by
  have h := hx.foldl (fun _ => Compare.enc) (fun i => Compare.initial (y i))
    (fun _ => Compare.step) ((hy.push true).push true)
    ⟨_,hy.short.plus 2,fun _ _ _ => Compare.size _ _⟩
    (fun _ _ _ hs hb _ => Compare.one hs hb)
  refine h.pop.head.congr fun i => congrArg List.singleton ?_
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact Compare.le_iff _ _)

theorem equal (hx : Works Γ x) (hy : Works Γ y) :
    Works Γ (fun i => [decide (x i = y i)]) := by
  apply ((hx.lex hy).band (hy.lex hx)).congr
  intro i
  exact congrArg List.singleton (Bool.eq_iff_iff.mpr (by
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]; exact le_antisymm_iff.symm))

end Works
end KSum.BT.One
