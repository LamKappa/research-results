import RP.Tempo.OnePath
namespace Tempo
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R85.Pack R85.Orders R85.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}


omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem Given.seedCount (hg : Given m x g) :
    Meter m x (fun i => Solver.seedLength (V i) (E i)) := by
  have he := hg.edges.totalCount
  have h₁ := he.mul hg.points.totalCount
  have h₂ := h₁.mul ((Meter.fixed _ _ (4*10^36)).mul h₁)
  exact he.mul h₂.need.width
end Tempo

namespace Tempo.Source
open QCode R85 R85.Input Stack
noncomputable section

theorem budget :
    Resource Sheet.count Sheet.bits Sheet.supply (fun i => word (Sparse.bits i.a)) :=
  Sheet.efficient (fun m => (Sheet.given m).seedCount.ready)

structure WithSeed extends Sheet where
  seed : ℕ

namespace WithSeed

def input (p : WithSeed) := pair p.supply (word p.seed)
def output (p : WithSeed) := word (Sparse.draw p.a p.seed)
def total (p : WithSeed) := p.bits + widthOf p.seed
def expense (p : WithSeed) : Scale → ℕ
  | .cells => p.count
  | .limbs => p.total

theorem unique : Function.Injective (fun p : WithSeed => encode p.input) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ e
  have h : pair p.supply (word x)=pair q.supply (word y) := Bin.inj_wire e
  have hp := congrArg Tempo.first h
  rw [first_pair,first_pair] at hp
  obtain rfl := Sheet.same hp
  have hh := congrArg rest h
  rw [rest_pair,rest_pair] at hh
  obtain rfl := QCode.sep hh
  rfl

theorem uniform (m : Scale) :
    Small (fun p : WithSeed => p.expense m) (fun p => m.size p.input) := by
  let s := fun p : WithSeed => p.expense m
  have hc : Small s (fun p => p.charge m) :=
    (Small.refl s).mono fun p => by cases m <;> simp [s,Sheet.charge,expense,total]
  have hs := hc.trans ((Sheet.uniform m).pull toSheet)
  have hw : Small s (fun p => room m p.seed) := by
    apply ((Small.refl _).add (Small.const _ 4)).mono
    intro p
    change m.size [↑p.seed] ≤ _
    rw [Scale.more,Scale.empty]
    cases m with
    | cells => simp [Scale.volume]
    | limbs =>
      have he := log_le ((width_iff _ p.seed).mp le_rfl)
      simp [Scale.volume,s,expense,total]
      omega
  exact (((Small.const _ 4).add ((Small.const _ 2).mul hs)).add hw).mono
    fun _ => m.upper ..

theorem given (m : Scale) :
    Given m input (fun p => p.a.core) := by
  have he : Refines m Sheet.supply input toSheet :=
    Fast.left (z:=fun p => word p.seed) (Fast.self ..)
  exact (Sheet.given m).via he
theorem value (m : Scale) : Ready m input seed :=
  Fast.right (y:=fun p => p.supply) (Fast.self ..)

theorem timed :
    Resource (fun p : WithSeed => p.count) total input output :=
  by_word (s:=expense) uniform (fun m => ((given m).sample (value m)).use)

theorem every_seed :
    ∃ b : Cmd, ∃ k : ℕ, ∀ p : WithSeed,
      Complete b (encode p.input) (encode p.output)
        (min ((p.total+2)^k) (((encode p.input).length+2)^k)) ∧
      (∀ Z : Option (Finset p.a.ID), ∀ t,
        Complete b (encode p.input) (encode (word Z)) t → Z=Sparse.draw p.a p.seed) ∧
      if p.a.graph.possible then
        ∃ F,Sparse.draw p.a p.seed=some F ∧ p.a.graph.serves F ∧ p.a.graph.forest F
      else Sparse.draw p.a p.seed=none := by
  obtain ⟨c,k,hc⟩ := timed.binary
  refine ⟨c,k,fun p => ⟨hc p,?_,?_⟩⟩
  · intro Z t ht
    exact QCode.sep (Bin.inj_wire (single_output ht (hc p)))
  split
  next h => exact Sparse.always p.a h _
  next h => exact (Sparse.impossible p.a h).2.1 _
end WithSeed
end
end Tempo.Source
