import StaticCore.CutLayers
namespace OnlineRTSP.Bit
open Stack Network Join Cut
variable {I : Type} {n : I → Nat} {s : I → Expr} {X Y : I → Type}
    [∀ i, Codec (X i)] [∀ i, Codec (Y i)]
    {l : ∀ i, List (X i)} {f : ∀ i, Mask (X i)}

theorem Calc.twoCases (h : Calc n s l) (g : ∀ i, List (X i) → Y i)
    (nil : Calc n s (fun i => g i []))
    (one : ∀ i a, g i [a]=g i [])
    (go : ∀ {J : Type} {z : J → Expr} (p : J → I) (x y : ∀ j, X (p j)) (v : ∀ j, List (X (p j))),
      (∀ j, l (p j)=x j::y j::v j) →
      Ready (fun j => n (p j)) z (fun j => s (p j)) →
      Calc (fun j => n (p j)) z x → Calc (fun j => n (p j)) z y →
      Calc (fun j => n (p j)) z v →
      Calc (fun j => n (p j)) z (fun j => g (p j) (x j::y j::v j))) :
    Calc n s (fun i => g i (l i)) := by
  apply h.listCases g nil
  intro J z p x t e ctx a b
  apply b.listCases (fun j r => g (p j) (x j::r))
  · exact (nil.pull p ctx).same (fun _ => (one ..).symm)
  · intro K z' q y u r ctx' d v
    exact go (fun i => p (q i)) (fun i => x (q i)) y u (fun i => by rw [e,r])
      (ctx.pull q ctx') (a.pull q ctx') d v

theorem Ready.xorList {u : I → Bits} (h : Ready n s u) :
    Ready n s (fun i => (u i).foldr (fun v t => v ^^ t) false) :=
  h.scalar false (fun t v => v ^^ t) (fun _ => 0) (fun a => by have := width_bool a;omega)
    (fun _ _ => by omega) (fun t v => v.xor t)

theorem Calc.toggle (h : Calc n s l) (g : Apply n s f) :
    Ready n s (fun i => Join.toggle (l i) (f i)) :=
  (h.vector g).use.xorList.same (fun i => by rw [List.foldr_map];rfl)

theorem Calc.masked (h : Calc n s l) (g : Apply n s f) :
    Calc n s (fun i => (l i).filter (f i)) :=
  h.filter f (fun a ctx => (g Visit.i (fun j => j.a) ctx a).use)

theorem flip_mask (g : Apply n s f) : Apply n s (fun i => neg (f i)) :=
  fun ⦃_ _⦄ p a ctx v => (g p a ctx v).use.not.calc

variable [∀ i, DecidableEq (X i)] [∀ i, Faithful (X i)]

theorem Pool.side (all : Pool n s l) {b : ∀ i, X i} {v : ∀ i, Stored.Table (X i) Bool}
    (g : Apply n s f) (u : Calc n s b) (t : Calc n s v) :
    Calc n s (fun i => cutSide (l i) (f i) (b i) (v i)) := by
  have mask := t.table (t.code.const false).calc
  have flip := (mask.atArg u).use
  apply all.data.save
  intro J z p x ctx a
  have now := (mask p x ctx a).use
  have q := flip.pull p ctx
  have p1 := (g p x ctx a).use
  apply Ready.calc
  apply (p1.and (q.ite now.not now)).same
  intro j
  simp only [Cut.trim,meet]
  split <;> rfl

theorem Pool.sideOptions (all : Pool n s l) {b : ∀ i, X i} {v : ∀ i, CutCode (X i)}
    (g : Apply n s f) (u : Calc n s b) (t : Calc n s v) :
    Calc n s (fun i => (v i).map (cutSide (l i) (f i) (b i))) := by
  apply t.option (fun i a => a.map (cutSide (l i) (f i) (b i)))
  · exact PT.const t.input .tip
  · intro J z p _ _ ctx a
    exact ((all.pull p ctx).side (g.pull p ctx) (u.pull p ctx) a).some

theorem Pool.bothSides (all : Pool n s l) {a b : ∀ i, X i}
    {t : ∀ i, List (X i)} {lookup : ∀ i, List (X i) → CutCode (X i)}
    (g : Apply n s f) (x : Calc n s a) (y : Calc n s b)
    (table : Apply n s lookup) (nodes : Calc n s t) :
    Calc n s (fun i => childAnswer (l i) (f i) (a i) (b i) (t i) (lookup i)) := by
  have left := table.atArg (nodes.masked g)
  have right := all.sideOptions (flip_mask g) x (table.atArg (nodes.masked (flip_mask g)))
  let test := fun i (r : CutCode (X i)) => match r with
      | some v => some (cutSide (l i) (f i) (b i) v)
      | none => (lookup i ((t i).filter (neg (f i)))).map (cutSide (l i) (neg (f i)) (a i))
  have out := left.option test right
    (fun p _ _ ctx v => ((all.pull p ctx).side (g.pull p ctx) (y.pull p ctx) v).some)
  exact out.same (fun i => by unfold childAnswer test;cases lookup i ((t i).filter (f i)) <;> rfl)

end OnlineRTSP.Bit
