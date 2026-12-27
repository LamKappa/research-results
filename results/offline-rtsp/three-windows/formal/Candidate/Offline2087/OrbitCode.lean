import Candidate.Offline2087.Orbit
import Candidate.Offline2087.PhaseCode
namespace Offline2087.Orbit
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Circle

section Product
variable {V : Type} (d : Space V) (ρ : Rat) (defaultValue : V)
def coordinate (b : Rat) (x : V) (l : List V) (j : Nat) : VisitAt V :=
  (((x::l)[j]?).getD defaultValue,(b+Network.length d x (l.take j))/ρ)

theorem assembled (l : List V) (x : V) (b : Rat) :
    (List.range (l.length+1)).map (coordinate d ρ defaultValue b x l)=list d ρ b x l := by
  induction l generalizing x b with
  | nil =>
    change [(x,(b+0)/ρ)]=[(x,b/ρ)]
    rw [Rat.add_zero]
  | cons y l ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,list]
    have step : coordinate d ρ defaultValue b x (y::l) ∘ Nat.succ =
        coordinate d ρ defaultValue (b+d.d x y) y l := by
      funext j
      simp only [Function.comp_apply,coordinate,List.take_succ_cons,next_length,Rat.add_assoc,
        List.getElem?_cons_succ]
    rw [step,ih]
    change (x,(b+0)/ρ)::_=(x,b/ρ)::_
    rw [Rat.add_zero]

variable [DecidableEq V]
def moment (l : List (VisitAt V)) (x : V) :=
  (((l.find? (fun p => decide (p.1=x))).getD (x,0))).2
def dial (l : List (VisitAt V)) : Offer.Rotation V := ⟨l.map Prod.snd,moment l⟩
theorem moment_mem {x : V} {l : List (VisitAt V)} (h : x ∈ l.map Prod.fst) :
    (x,moment l x) ∈ l := by
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
  unfold moment
  generalize e : l.find? (fun q => decide (q.1=p.1))=f
  cases f with
  | none =>
    have q := List.find?_eq_none.mp e p m
    simp at q
  | some t =>
    have s := List.mem_of_find?_eq_some e
    have b := List.find?_some e
    have k : t.1=p.1 := of_decide_eq_true b
    change (p.1,t.2) ∈ l
    rw [←k];exact s

theorem dial_ok {d : Space V} {ρ H : Rat} {l : List (VisitAt V)}
    (h : CirclePath d ρ H l) {x : V} (m : x ∈ l.map Prod.fst) :
    (dial l).chosen x ∈ (dial l).positions ∧ 0≤(dial l).chosen x ∧ (dial l).chosen x≤H :=
  ⟨List.mem_map.mpr ⟨_,moment_mem m,rfl⟩,h.range (x,moment l x) (moment_mem m)⟩
end Product

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {d : ∀ i, Space (V i)} {l : ∀ i, List (V i)} {r : ∀ i, List (VisitAt (V i))}
    {x : ∀ i, V i} {ρ H t b : I → Rat}

omit dv fv in
theorem list_code (h : Apply n s (fun i => fare (d i))) (m : Ready n s ρ)
    (a : Ready n s b) (o : Calc n s x) (u : Calc n s l) :
    Calc n s (fun i => list (d i) (ρ i) (b i) (x i) (l i)) := by
  have z := Program.range1 u
  apply Calc.same (a:=fun i => (List.range ((l i).length+1)).map
    (coordinate (d i) (ρ i) (x i) (b i) (x i) (l i))) _ (fun i => assembled ..)
  apply z.map
  intro y j ctx
  have v := o.pull Visit.i ctx
  have w := u.pull Visit.i ctx
  have q := ((v.cons w).index j.use).getD v
  have amount := (Program.moves v (Program.take w j.use)).sumOn (h.pull Visit.i ctx)
  exact q.pair (((a.pull Visit.i ctx).ratAdd amount).ratDiv (m.pull Visit.i ctx)).calc

theorem dial_code (u : Calc n s r) : Channel.Dial n s V (fun i => dial (r i)) := by
  refine ⟨(u.map (fun _ => Prod.snd) (fun t _ => t.snd)).use,?_⟩
  intro J y f v ctx p
  have q := (u.pull f ctx).find (fun j a => decide (a.1=v j))
    (fun t c => t.fst.eq (p.pull Visit.i c))
  exact (q.getD (p.pair (ctx.const (0:Rat)).calc)).snd

omit dv fv in
theorem rotate_code (h : Ready n s H) (p : Ready n s t) (u : Calc n s r) :
    Calc n s (fun i => rotate (H i) (t i) (r i)) := by
  have b : Apply n s (fun i => @crossing (V i) (H i) (t i)) := by
    intro J y f v ctx c
    exact ((h.pull f ctx).ratLe (c.snd.use.ratAdd (p.pull f ctx))).calc
  have l := (u.masked b).append
    (u.filter (fun i v => !crossing (H i) (t i) v)
      (fun v c => ((b.pull Visit.i c).atArg v).use.not))
  apply l.map (fun i => shift (H i) (t i))
  intro y v c
  exact v.fst.pair (Channel.wrap_code (h.pull Visit.i c) v.snd.use (p.pull Visit.i c)).calc
end Offline2087.Orbit
