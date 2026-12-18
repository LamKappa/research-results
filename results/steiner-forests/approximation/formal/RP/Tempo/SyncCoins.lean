import RP.Tempo.SyncSolve

/-! Tokens -/
namespace Tempo.Joint
open R85 Finset QCode
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)] {m : I → Scale} {x : I → Word}
    {a : ∀ i,A i} {n k : I → ℕ}

theorem Meter.replicate (hn : Meter m x n) (ha : Ready m x a) :
    Ready m x (fun i => List.replicate (n i) (a i)) :=
  (hn.list.map (fun i _ => a i) fun r _ _ _ => ha.via r).change fun i =>
    by rw [List.map_const',List.length_range]

theorem Meter.two (hn : Meter m x n) : Ready m x (fun i => (2:ℕ)^n i) := by
  apply Ready.ofNat
  refine (hn.replicate (Ready.fixed _ _ (2:ℚ))).product.change fun _ => ?_
  rw [List.prod_replicate,Nat.cast_pow,Nat.cast_ofNat]

theorem Meter.width (hn : Meter m x n) : Meter m x (fun i => widthOf (n i)) := by
  have ht := hn.list.toSet.keep (fun i j => 2^j < n i)
    (fun r _ ha he =>
      let h := hn.via r
      let hp := h.smaller ha (fun i => (List.mem_range.mp (List.mem_toFinset.mp (he i))).le)
      (h.ready.natLe hp.two).neg.iff fun _ => not_le)
  exact ht.amount.change fun _ => width_count _

theorem Meter.need (hn : Meter m x n) : Meter m x (fun i => R85.need (n i)) :=
  ((Meter.fixed _ _ 200000).mul hn).add (((Meter.fixed _ _ 101348).mul hn).mul hn)

theorem Meter.bag (hn : Meter m x n) :
    Meter m x (fun i => (2:ℕ)^bits (n i)) :=
  ((Meter.fixed _ _ 1).add ((Meter.fixed _ _ 2).mul hn.need)).smaller
    hn.need.width.two (fun _ => tickets_polynomial _)
end Tempo.Joint

/-! Coupon -/
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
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
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.marketValue (hm : Ready m x M) :
    Ready m x (fun i => (M i).singles.norm) :=
  (Ready.fixed m x (1:ℚ)).add ((Ready.fixed _ _ R85.p).mul
    (hm.papers.ids.setSum _ fun r v hv _ => hm.massAt r v hv))
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.quota (hm : Ready m x M) (hu : Ready m x u) :
    Ready m x (fun i => (M i).singles.exactTickets (u i)) :=
  ((hm.papers.bag.ready.coe.mul (Ready.fixed _ _ R85.p)).mul
    (hm.massAt.atValue hu)).div hm.marketValue
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.coupons (hm : Ready m x M) (hu : Ready m x u) :
    Meter m x (fun i => (M i).singles.tickets (u i)) := by
  have he (i) : (M i).singles.tickets (u i) ≤ (M i).singles.size := by
    let hp := (M i).singles
    have ht : hp.tickets (u i) ≤ hp.used :=
      single_le_sum (f:=hp.tickets) (fun _ _ => Nat.zero_le _) (mem_univ _)
    exact ht.trans hp.used_le
  exact hm.papers.bag.smaller ((hm.papers.bag.integerBelow (hm.quota hu)).change
    fun i => integer_eq (he i) ((M i).singles.rounds (u i))) he
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.stubs (hm : Ready m x M) :
    Ready m x (fun i => (M i).singles.pool) := by
  have hv : Ready m x (fun i => List.ofFn (fun j : Fin (M i).count => j)) :=
    hm.papers.positions.change fun _ => (List.ofFn_id _).symm
  exact hv.concatMap _ fun r _ he _ => ((hm.via r).coupons he).replicate he.some
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.menuDraw (hm : Ready m x M) (hj : Ready m x id) :
    Ready m x (fun i => (M i).singles.draw (id i)) :=
  ((hm.stubs.getOpt hj.value).fromOption (Ready.none ..)).change
    fun i => (interval_spec (M i).singles.tickets
      (List.ofFn (fun j : Fin (M i).count => j)) (id i).val).symm
end Tempo.Joint

/-! Seed -/
namespace Tempo.Joint
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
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
end Tempo.Joint

/-! FairBits -/
namespace Tempo.Joint
open QCode R85

theorem Ready.readBits {I : Type} {x : I → Word} {m : I → Scale} {l : I → List Bool}
    (hl : Ready m x l) : Ready m x (fun i => Bin.decode (l i)) := by
  have ht : Tame m x (fun _ => 0) l (fun _ => Nat.bit) := by
    apply Tame.within (hl.lengthBound.add (Small.const _ 4))
    intro i t he
    exact (code_width _ t.length (Bin.decode t)
      ((Bin.rank_iff ..).mp (Bin.fitDigits t))).trans (Nat.add_le_add_right he.length_le 4)
  apply hl.induct (Ready.fixed m x 0) ht
  intro J j y r a b ha hb _
  have hd := (Ready.fixed (m ∘ j) y (2:ℕ)).mulNat hb
  exact (ha.flag.ite (hd.addNat (Ready.fixed (m ∘ j) y 1)) hd).change
    fun i => by cases a i <;> rfl
namespace Source
open Tempo.Source R85.Input R85.Wire
end Source
end Tempo.Joint
