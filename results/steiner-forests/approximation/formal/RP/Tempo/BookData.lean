import RP.Tempo.Bids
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

open R85.Parcel R85.Net R85.Parcel.Bucket R85.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}

open R85.Orders

theorem Public.billing (hh : Public m x g P h)
    (M : Setup) (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (a : ∀ i,(g i).HighRun (P i) (h i)) :
    Ready m x (fun i => bookData (Net.book (a i) (M.propose (hp i)))) := by
  apply hh.labels.inhabited.branch
  · intro J j y r he
    have ht := hh.via r
    have hw := (ht.shop M (fun _ => hp _) he).rounds.ready
    have hu := ht.purchases M (fun _ => hp _) he
    exact (hu.salesBook hw (fun i => (a (j i)).actual)).change fun i => by
      rw [Net.book,dite_eq_left (he i)];rfl
  intro J j y r he
  exact (emptyBook m y (fun i => E (j i)) (fun i => D (j i))).change fun i => by
    rw [Net.book,dite_eq_right (he i)];rfl

omit [(i : I) → DecidableEq (D i)] in
theorem Given.ordinaryData (hg : Given m x g) (hp : Ready m x P) :
    Public m x g P (fun i => (g i).ordinary (order (E i)) (P i)) :=
  hg.atPrefix hp hg.edges.serial

theorem Given.books (hg : Given m x g) (hp : Ready m x P) (M : Setup) :
    Ready m x (fun i => bookData (M.market (g i) (order (E i)) (P i))) := by
  apply hg.possible.branch
  · intro J j y r ho
    have hh := (hg.ordinaryData hp).via r
    have hw (i) := (g (j i)).ordinary_spec (ho i) (order (E (j i))) (listed _) (P (j i))
    have hz := hh.billing M hw (fun i => Track.upper _ (hw i))
    exact hz.change fun i => by rw [Setup.market,dite_eq_left (And.intro (ho i) (listed _))]
  intro J j y r ho
  exact (emptyBook m y (fun i => E (j i)) (fun i => D (j i))).change fun i => by
    rw [Setup.market,dite_eq_right (fun h => ho i h.1)]

theorem Given.bids (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => bookData (Orders.row (g i) (order (E i)) (P i))) :=
  hg.books hp (R85.Era.Season.Scene.fixed ())

end Tempo
