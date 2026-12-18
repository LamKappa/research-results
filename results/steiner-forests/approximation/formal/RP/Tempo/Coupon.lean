import RP.Tempo.Tokens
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
  have hl := (hm.quota hu).floor
  apply hm.papers.bag.smaller (Ready.ofNat (hl.change fun i => exact_floor
    ((M i).singles.rounds (u i))))
  intro i
  let hp := (M i).singles
  have he : hp.tickets (u i) ≤ hp.used :=
    single_le_sum (f:=hp.tickets) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact he.trans hp.used_le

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
end Tempo

namespace Tempo.Coupon
open R85 Finset
variable {E D : Type}
def number (M : Market E D) (j : ℕ) : Fin (2^bits M.count) :=
  ⟨j % M.singles.size,Nat.mod_lt _ M.singles.size_pos⟩
def choice (M : Market E D) (j : ℕ) := M.singles.draw (number M j)
end Tempo.Coupon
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


omit [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] [∀ i,Fintype (E i)] in
theorem Ready.coupon (hm : Ready m x M) (hj : Ready m x seed) :
    Ready m x (fun i => Coupon.choice (M i) (seed i)) :=
  hm.menuDraw (id:=fun i => Coupon.number (M i) (seed i)) (Ready.fin
    (hj.modNat hm.papers.bag.ready (fun i => (M i).singles.size_pos)))

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.future (hm : Ready m x M) (hj : Ready m x seed) :
    Ready m x (fun i => seed i / (M i).singles.size) :=
  hj.divNat hm.papers.bag.ready (fun i => (M i).singles.size_pos)
end Tempo
