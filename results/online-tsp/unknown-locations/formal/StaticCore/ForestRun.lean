import StaticCore.ForestBits
namespace OnlineRTSP.Bit
open Stack Network

variable {U : Type} [DecidableEq U] [Codec U]

def connect (l : List U) (a : U) (w : Edge U → Rat) (c : Marking U) :=
  (cheapestEdge w (Network.menu l c)).map (fun e => (e,link a c e))

omit [Codec U] in
theorem connect_eq (l : List U) (a : U) (w : Edge U → Rat) (k : Nat) (c : Marking U) :
    (listing (connect l a w) k c).2=kruskal l a w k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [listing,connect,kruskal]
    cases cheapestEdge w (Network.menu l c) with
    | none => rfl
    | some e => exact congrArg (List.cons e) (ih _)

omit [DecidableEq U] in
theorem edge_width {pool : List U} (full : ∀ x, x ∈ pool) (e : Edge U) :
    width e ≤ 2*width pool+1 := by
  change width (e.1,e.2) ≤ _
  rw [width_pair]
  have := width_mem (full e.1);have := width_mem (full e.2);omega

theorem connect_good {pool : List U} (full : ∀ x, x ∈ pool) (l : List U) (a : U)
    (w : Edge U → Rat) (k : Nat) :
    SafeList (connect l a w) (fun c => width c.free ≤ k) (2*width pool+1) := by
  constructor
  intro x e y h u
  obtain ⟨v,_,e'⟩ := Option.map_eq_some_iff.mp u
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
  exact ⟨Nat.le_trans (sub_width List.erase_sublist) h,edge_width full _⟩
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs l roots : ∀ i, List (V i)}
    {a b : ∀ i, V i} {e : ∀ i, Edge (V i)}
    {d : ∀ i, Space (V i)} {w : ∀ i, Edge (V i) → Rat} {g : ∀ i, Graph (V i)}

theorem Pool.forest (h : Pool n s vs) (data : Calc n s l) (start : Calc n s roots)
    (root : Calc n s a) (cost : Apply n s w) :
    Calc n s (fun i => rootedForest (l i) (roots i) (a i) (w i)) := by
  let S := fun i => startLabels (l i) (roots i) (a i)
  have initial := h.labels data start root
  have fuel := initial.snd.asDisplay.num
  have cap := ((Bounded.const n 2).times h.bound).plus (Bounded.const n 1)
  have wide := ((foot h.bound h.bound).plus initial.snd.bound).plus (Bounded.const _ 1)
  have run : Calc n s (fun i => (listing (connect (l i) (a i) (w i)) (S i).free.length (S i)).2) := by
    apply fuel.collect (fun i => marking (vs i))
      (fun i c => width c.free ≤ width (S i).free)
      initial (fun _ => Nat.le_refl _) cap wide
    · intro i x g
      rw [marking,width_pair]
      exact Nat.add_le_add (Nat.add_le_add (saved_width (Nat.le_refl _)
        (fun _ _ => width_mem (h.full i _))) g) (Nat.le_refl _)
    · exact fun i => connect_good (h.full i) _ _ _ _
    · intro J z p y _ ctx mark
      have g := h.pull p ctx
      have r := root.pull p ctx
      have edges := (g.menu (data.pull p ctx) r mark).minEdge (cost.pull p ctx)
      have out := edges.option (fun j x => x.map (fun e => (e,marking (vs (p j))
        (Network.link (a (p j)) (y j) e)))) (PT.const ctx.input .tip)
        (fun q _ _ next edge => (edge.pair ((g.pull q next).link (r.pull q next)
          (mark.pull q next) edge)).some)
      exact out.same (fun j => by simp only [connect,Option.map_map];rfl)
  exact run.same (fun _ => connect_eq ..)

theorem Pool.spanning (h : Pool n s vs) (data : Calc n s l)
    (root : Calc n s a) (cost : Apply n s w) :
    Calc n s (fun i => Network.spanning (l i) (a i) (w i)) :=
  h.forest data root.singleton root cost

end OnlineRTSP.Bit
