import Word3.Static
import Word3.Numbering

/-! One digit of a variable width word can itself be a fixed finite
object. Allow the caller to request any digit in any larger context. -/
set_option autoImplicit false
namespace Word3.Ram

variable {X Y A B U : Type} {C : Context X} {D : Context Y}
    {N M : X → ℕ} {π : Y → X} {v : (x : X) → Fin (N x) → A}

structure Width (C : Context X) (N : X → ℕ) : Prop where
  read : NatFast C N
  short : LogCount C.n N

theorem Width.pull (h : Width C N) (e : Embeds D C π) :
    Width D (fun y => N (π y)) :=
  ⟨e.nat h.read,e.length h.short⟩

theorem Width.const (C : Context X) (k : ℕ) : Width C (fun _ => k) :=
  ⟨NatFast.const C k,LogCount.constant _ _⟩

theorem Width.left (h : Width C N) (k : ℕ) : Width C (fun x => k*N x) :=
  ⟨(NatFast.const _ _).mul h.read,h.short.left k⟩

theorem Width.right (h : Width C N) (k : ℕ) : Width C (fun x => N x*k) :=
  ⟨h.read.mul (NatFast.const _ _),h.short.right k⟩

theorem Width.add (h : Width C N) (g : Width C M) : Width C (fun x => N x+M x) :=
  ⟨h.read.add g.read,h.short.add g.short⟩

theorem Width.sub (h : Width C N) (g : NatFast C M) : Width C (fun x => N x-M x) :=
  ⟨h.read.sub g,h.short.of_le (fun _ => Nat.sub_le ..)⟩

theorem Width.capacity (h : Width C N) (b : ℕ) : NatFast C (fun x => b^N x) :=
  h.read.fixedPower h.short b

theorem Width.log (h : NatFast C N) {b : ℕ} (hb : 2 ≤ b) :
    Width C (fun x => Nat.log b (N x)) := ⟨h.log hb,h.word.log hb⟩

theorem Width.clog (h : NatFast C N) {b : ℕ} (hb : 2 ≤ b) :
    Width C (fun x => Nat.clog b (N x)) := ⟨h.clog hb,h.word.clog hb⟩

theorem Embeds.chain {Z : Type} {E : Context Z} {τ : Z → Y}
    (i : Embeds D C π) (j : Embeds E D τ) : Embeds E C (fun z => π (τ z)) :=
  ⟨fun z => (j.n z).trans (i.n _),i.first.trans j.first,
    fun z => (j.fence z).trans (i.fence _),fun h => i.ready (j.ready h)⟩

theorem Context.self (C : Context X) : Embeds C C id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h⟩

structure Series (C : Context X) {N : X → ℕ} (v : (x : X) → Fin (N x) → A) : Prop where
  get : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
      Static E (fun y => v (π y) (j y))

theorem Series.pull (h : Series C v) (e : Embeds D C π) :
    Series D (N:=fun y => N (π y)) (fun y => v (π y)) :=
  ⟨fun i j hj => h.get (e.chain i) j hj⟩

theorem Series.read (h : Series C v) (i : (x : X) → Fin (N x))
    (hi : NatFast C (fun x => (i x).val)) : Static C (fun x => v x (i x)) :=
  h.get C.self i hi

theorem Series.map (h : Series C v) (g : A → B) :
    Series C (N:=N) (fun x i => g (v x i)) :=
  ⟨fun i j hj => (h.get i j hj).map g⟩

theorem Series.pair [Fintype A] {w : (x : X) → Fin (N x) → B}
    (h : Series C v) (g : Series C w) : Series C (N:=N) (fun x i => (v x i,w x i)) :=
  ⟨fun i j hj => (h.get i j hj).pair (g.get i j hj)⟩

theorem Series.zip [Fintype A] {w : (x : X) → Fin (N x) → B}
    (h : Series C v) (g : Series C w) (F : A → B → U) :
    Series C (N:=N) (fun x i => F (v x i) (w x i)) :=
  (h.pair g).map (Function.uncurry F)

theorem Series.change {u : (x : X) → Fin (N x) → A} (h : Series C v)
    (e : ∀ x, v x = u x) : Series C u := (funext e : v=u) ▸ h

theorem Series.pack (h : Series C v) (w : Width C N) {b : ℕ} (hb : 0 < b)
    (e : A ≃ Fin b) :
    NatFast C (fun x => (Numbering.vectors e (N x) (v x)).val) :=
  NatFast.pack hb w.read w.short.tiny (w.short.pow b) (fun x i => e (v x i))
    fun i j hj => h.get i j hj (fun a => (e a).val)

theorem Series.unpack [Fintype A] {b : ℕ} (hb : 0 < b) (e : A ≃ Fin b)
    (w : Width C N) (h : NatFast C (fun x => (Numbering.vectors e (N x) (v x)).val)) :
    Series C v := by
  constructor
  intro Y E π emb j hj
  apply Static.decode (fun a => (e a).val) (fun _ _ h => e.injective (Fin.ext h))
  have hw := (emb.length w.short).of_le (fun y => (j y).isLt.le)
  apply ((emb.nat h).fixedDigit hj hw b hb).change
  intro y
  have q := Numbering.raw_digit e (Numbering.vectors e (N (π y)) (v (π y))) (j y)
  rw [Equiv.symm_apply_apply] at q
  exact q.symm

end Word3.Ram
