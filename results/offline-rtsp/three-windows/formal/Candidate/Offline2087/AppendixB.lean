import Candidate.Offline2087.ExtensionAPI

/-! Appendix B, with exactly the positive part of the unmet target
as the per-vertex request. An old row may include an arbitrary identifier
and the entire old physical forest in its immutable payload. -/
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Distribution Quota
variable {V A : Type}
def deficit (B : Roots A V) (l : Table A) (t : V → Rat) (x : V) :=
  max 0 (t x-source B l x)

structure Premises (vs : List V) (o : V) (B : Roots A V) (l : Table A)
    (t : V → Rat) (z : Cap V) : Prop where
  full : ∀ v, v ∈ vs
  clean : vs.Nodup
  live : normalized l
  source : ∀ r ∈ l, B r.1 o=true
  target : ∀ v, 0≤t v ∧ t v≤1
  nn : ∀ e, 0≤z e
  balanced : Split.balanced vs z
  incoming : ∀ S : Side V, S o=false → ∀ v, S v=true →
    max 0 (t v - Split.source B l v) ≤ cut vs z (flip S)

variable {vs : List V} {o : V} {B : Roots A V} {l : Table A} {t : V → Rat} {z : Cap V}

theorem Premises.ready (h : Premises vs o B l t z) :
    Inputs vs o B l t (deficit B l t) z := by
  refine ⟨⟨h.full,h.clean,h.nn,h.balanced,?_⟩,h.live,?_,fun v => (h.target v).2,?_⟩
  · intro S v x
    by_cases a : S o=false
    · rw [h.balanced];exact h.incoming S a v (by grind)
    · have b := h.incoming (flip S) (by unfold flip;grind) v (by unfold flip;grind)
      have k : flip (flip S)=S := by funext y;simp [flip]
      rw [k] at b;exact b
  · apply Eq.trans _ h.live.2
    apply sumOn_congr;intro r m
    exact ite_eq_left (h.source _ m)
  · intro v _;unfold deficit;grind

variable [DecidableEq V]
def expansion (vs : List V) (o : V) (B : Roots A V) (l : Table A) (t : V → Rat) (z : Cap V) :=
  extend vs o B l t (deficit B l t) z

theorem Premises.extension (h : Premises vs o B l t z) :
    let W := expansion vs o B l t z
    normalized W ∧ W.length≤l.length+overhead vs ∧
    (∀ p, Distribution.mass (old W) p = Distribution.mass l p) ∧
    (∀ v, t v≤covered B W v) ∧
    (∀ e, used W e ≤ z e) ∧
    ∀ w∈W, (∃ u∈l, w.1.1=u.1) ∧ Branch (B w.1.1) w.1.2 ∧
      ∀ e∈w.1.2, B w.1.1 e.2=false := by
  obtain ⟨a,b,c⟩ := h.ready.result
  refine ⟨a.norm,count vs o B l t _ z,?_,c,a.cost,?_⟩
  · intro p
    unfold expansion;rw [b.prior,old,seed,map_mass,map_mass]
  · intro w m
    obtain ⟨x,y,r⟩ := b.lineage _ m
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp y
    exact ⟨⟨v,k,r⟩,a.rooted _ m,fun e n => ((a.rooted _ m).ends n).2.2⟩

namespace Code
open OnlineRTSP.Stack OnlineRTSP.Bit
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {A : I → Type} [ca : ∀ i, Codec (A i)]
    {B : ∀ i, Roots (A i) (V i)}
    {vs : ∀ i, List (V i)} {l : ∀ i, Rows (A i) (V i)}
    {g : ∀ i, Graph (V i)} {z : ∀ i, Cap (V i)}
    {p o : ∀ i, V i} {r : ∀ i, V i → Rat}
    {D : I → Nat} {e : ∀ i, Edge (V i)} {b : I → Rat}
    {base : ∀ i, Distribution.Table (A i)} {target : ∀ i, V i → Rat}

omit dv fv in
theorem unmet (root : RootProgram n s A V B) (data : Calc n s base)
    (goals : Apply n s target) :
    Apply n s (fun i => deficit (B i) (base i) (target i)) := by
  intro J y k v ctx p
  have a := root.pull k ctx
  have need : Apply (fun j => n (k j)) y (fun j x => B (k j) x (v j)) := by
    intro K z h b w u
    have v := (a.pull h w).atArg (u.pair (p.pull h w))
    exact v
  have t := mass_code (data.pull k ctx) need
  exact ((ctx.const (0:Rat)).ratMax (((goals.pull k ctx).atArg p).use.ratSub t)).calc

theorem expansion (pool : Pool n s vs) (home : Calc n s o) (root : RootProgram n s A V B)
    (data : Calc n s base) (cap : Apply n s z) (goals : Apply n s target)
    (good : ∀ i, Premises (vs i) (o i) (B i) (base i) (target i) (z i)) :
    Calc n s (fun i => Split.expansion (vs i) (o i) (B i) (base i) (target i) (z i)) :=
  extend pool home root data cap goals (unmet root data goals) (fun i => (good i).ready)

end Code
end Offline2087.Split
