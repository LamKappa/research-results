import RP.SF167.SimpleMenu
namespace Tempo.Joint
open QCode R67 R67.Auction
instance orderCode {T X : Type} [QCode T] [QCode X] : QCode (Trade T X) where
  word w := word (w.actual,w.names,w.cost)
  sep := by
    intro x y he
    have hh := QCode.sep he
    cases x;cases y;simp_all
end Tempo.Joint
namespace Tempo.Joint
open scoped Classical
noncomputable section
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a c : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Parcel
variable {s : ∀ i,Prices (D i)} {b : ∀ i,ListOf (D i)} {u v : ∀ i,Mask (D i)} {t : I → ℚ}
open R67.Pricing R67.Auction
namespace Public
variable (hh : Public m x g P h) (hp : ∀ i,((g i).labels (P i) (h i)).Nonempty)
  {K : ∀ i,Finset (Mask (D i))} {b₀ : ∀ i,Bid (E i) (D i)}
include hh


omit [(i : I) → DecidableEq (D i)] in
theorem tol : Ready m x (fun i => (desk (g i) (P i) (h i) (hp i)).tol) :=
  ((Ready.fixed _ _ ε).mul (hh.labels.setSum _ fun r _ he _ =>
    (hh.via r).exposure he)).div hh.labels.card.coe

theorem capped (hs : CanCall m x s) :
    CanCall m x (fun i => (desk (g i) (P i) (h i) (hp i)).shown (s i)) :=
  fun ⦃_ _ _⦄ r u hu =>
    (((hh.via r).preferred hu).flag.ite (Ready.fixed _ _ R67.r)
       (Ready.fixed _ _ quoteCap)).ratMin (hs r u hu)
theorem award (hs : CanCall m x s) :
    CanCall m x (fun i => (desk (g i) (P i) (h i) (hp i)).award (s i)) :=
  fun ⦃_ _ _⦄ r u hu =>
    (Ready.fixed _ _ (0:ℚ)).ratMax ((((Ready.fixed _ _ p).mul (hh.capped hp hs r u hu)).mul
      ((hh.via r).exposure hu)).subRat ((hh.tol hp).via r))

theorem rankPrizes (hs : CanCall m x s) (hk : Ready m x K) (h₃ : ∀ i,(K i).card≤3) :
    Ready m x (fun i => Pricing.prizes (g i) (P i) (h i) (hp i) (s i) (K i)) := by
  have ha := hh.graph.names.alphabet hk 3 h₃
  apply hh.labels.keep
  intro J j y r u hu _
  exact ((hu.setMem (ha.via r)).iff (fun _ => Parcel.in_alphabet)).and
    ((Ready.fixed _ _ 0).ratLt (hh.award hp hs r u hu))

theorem eligibleOrders (hs : CanCall m x s) :
    Ready m x (fun i => contenders (g i) (P i) (h i) (hp i) (s i)) := by
  apply hh.rankMenu.keep
  intro J j y r k hk he
  have hl := (hh.via r).rankPrizes (fun t => hp (j t)) (hs.via r) hk.proj1
    (fun i => ((Pricing.in_menu ..).mp (he i)).2.1)
  exact ((Ready.fixed _ _ p).mul ((hh.graph.via r).bill hk.proj2)).ratLt
    (hl.setSum _ fun t _ hv _ => hh.award hp hs (r.comp t) _ hv)

theorem rankSale (hs : CanCall m x s) :
    Ready m x (fun i => rankSearch (g i) (P i) (h i) (hp i) (s i)) := by
  apply (hh.eligibleOrders hp hs).serial.headOpt.mapOpt
  intro J j y r a ha he
  have hk := (hh.via r).rankPrizes (fun t => hp (j t)) (hs.via r) ha.proj1
    (fun i => ((Pricing.in_menu ..).mp (mem_filter.mp
      (mem_serial.mp (List.mem_of_mem_head? (he i)))).1).2.1)
  have hg := hh.graph.via r
  exact (ha.proj2.bid (hg.compressed (hh.prior.via r) ha.proj2) hk).zip
    (hk.zip (hg.bill ha.proj2))

omit [(i : I) → DecidableEq (D i)] in
theorem prize (hs : CanCall m x s) (ht : Ready m x t) :
    CanCall m x (fun i => Parcel.prizes (g i) (P i) (h i) (s i) (t i)) :=
  fun ⦃_ _ _⦄ r u hu =>
    (Ready.fixed _ _ (0:ℚ)).ratMax ((((Ready.fixed _ _ p).mul (hs r u hu)).mul
      ((hh.via r).exposure hu)).subRat (ht.via r))

omit [(i : I) → DecidableEq (D i)] in
theorem accept (hs : CanCall m x s) (ht : Ready m x t) (hb : Ready m x b₀) :
    Ready m x (fun i => acceptedSale (g i) (P i) (h i) (s i) (t i) (b₀ i)) := by
  have hl : Ready m x (fun i => billed (g i) (P i) (h i) (s i) (t i) (b₀ i)) :=
    hb.bidFields.proj2.proj2.keep _ fun r _ ha _ =>
      (ht.via r).ratLt (((Ready.fixed _ _ p).mul (hs r _ ha)).mul ((hh.via r).exposure ha))
  exact (hb.bidFields.proj1.bid hb.bidFields.proj2.proj1 hl).zip
    (hl.zip (hh.graph.bill hb.bidFields.proj1))

theorem winners (M : Setup) (hd : Ready m x d) (hs : CanCall m x s) (ht : Ready m x t)
    (hg : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => Parcel.winners (g i) (P i) (h i) M (d i) (s i) (t i)) :=
  (hh.search M hd (hh.prize hs ht) hg).mapOpt _ fun r _ hv _ =>
    (hh.via r).accept (hs.via r) (ht.via r) hv

theorem test (M : Setup) (hd : Ready m x d) (hs : CanCall m x s)
    (hg : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => dualTest (g i) (P i) (h i) (hp i) M (d i) (s i)) := by
  have hr := hh.rankSale hp hs
  apply hr.byOption
  · intro J j y r he
    exact ((hh.winners M hd hs (hh.tol hp) hg).via r).change fun i => by rw [dualTest,he]
  intro J j y r a ha he
  exact ha.some.change fun i => by rw [dualTest,he]
end Public
end
end Tempo.Joint
