import RP.Tempo.SampleStream
namespace Tempo
open QCode Finset

theorem natural_mono (m : Scale) {k n : ℕ} (e : k≤n) :
    room m k ≤ room m n+1 := by
  change m.size [↑k] ≤ m.size [↑n]+1
  rw [Scale.more,Scale.more,Scale.empty]
  cases m with
  | cells => simp [Scale.volume]
  | limbs =>
    have hk : k.log2 ≤ n.log2+1 := by
      by_cases h : n=0
      · subst n; have := Nat.eq_zero_of_le_zero e; simp [this]
      exact log_le (e.trans ((Nat.log2_lt h).mp (Nat.lt_succ_self _)).le)
    simp [Scale.volume]
    omega

theorem Ready.boundedNum {I : Type} {m : Scale} {x : I → Word} {n : I → ℕ}
    (h : Ready m x n) : Capped m x (fun i k => k≤n i) :=
  ⟨_,h.space.add (Small.const _ 1), fun _ _ h => natural_mono _ h⟩
end Tempo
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

variable {seed : I → ℕ} {id : ∀ i,Fin (2^R85.bits (M i).count)}

variable {s : ∀ i,Coin.State (E i)}

omit [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.roll (hm : Ready m x M) (hp : Ready m x P) (hj : Ready m x seed) :
    Ready m x (fun i => Coin.roll (M i).singles (P i) (seed i)) := by
  have hh : Ready m x (fun i => Coin.get (M i).singles (seed i)) := hm.coupon hj
  apply hh.byOption
  · intro J j y r he
    have ht := (hp.union hm.register.proj1).zip (hj.zip (Ready.fixed m x false))
    exact (ht.via r).change fun i => by rw [Coin.roll,he];rfl
  intro J j y r a ha he
  have ht := (hp.via r).union (hm.bidAt r a ha).bidFields.proj1
  exact (ht.zip (((hm.future hj).via r).zip (Ready.fixed m y true))).change
    fun i => by rw [Coin.roll,he];rfl

namespace Given
variable (hg : Given m x g)
include hg
theorem advance (hs : Ready m x s) :
    Ready m x (fun i => Coin.step (Orders.randomized (g i)) (s i)) :=
  hs.proj2.proj2.flag.ite ((hg.row hs.proj1).roll hs.proj1 hs.proj2.proj1) hs

theorem onePath (hj : Ready m x seed) :
    Ready m x (fun i => (g i).free ∪ (((Orders.randomized (g i)).random (Fintype.card (E i))
      (g i).free).readWord (seed i))) := by
  have hb := Capped.uni (Ready.fixed m x (univ:Finset Bool))
  have hc := (Capped.field hg.edges).pair (hj.boundedNum.pair hb)
  have ht := hg.free.zip (hj.zip (Ready.fixed m x true))
  have hv := hc.cycle (f:=fun i => Coin.step (Orders.randomized (g i)))
    hg.edges.totalCount ht (fun i k _ => ⟨trivial,Coin.remains _ _ _,trivial⟩)
    (fun r _ hz _ => (hg.via r).advance hz)
  have hr := hv.proj1.union (hg.row hv.proj1).register.proj1
  exact (hv.proj2.proj2.flag.ite hr hv.proj1).change fun i => Coin.trajectory .. 

theorem sampled (hj : Ready m x seed) :
    Ready m x (fun i => (((Orders.randomized (g i)).totalRandom (g i)
      (order (E i))).readWord (seed i))) := by
  apply (hg.finish (hg.onePath hj)).change
  intro i
  rw [R85.Program.totalRandom,Coin.image]
  simp only [Net.finish,← union_assoc,union_idempotent]

theorem sample (hj : Ready m x seed) :
    Ready m x (fun i => Solver.sample (g i) (seed i)) := by
  have ht := (hg.guard hg.edges.serial).ite (hg.pre hg.edges.serial).some (hg.sampled hj)
  refine (hg.possible.ite ht (Ready.none ..)).change ?_
  intro i
  unfold Solver.sample Solver.lottery Solver.accepts Solver.direct Orders.random
  simp only [Orders.order]
  by_cases h : (g i).possible
  · by_cases e : Solver.passes (g i) (univ:Finset (E i)).serial=true
    · simp only [ite_eq_left h,ite_eq_left e,Lottery.readWord]
    simp only [ite_eq_left h,ite_eq_right e]
  simp only [ite_eq_right h,Lottery.readWord]
end Given
end Tempo
