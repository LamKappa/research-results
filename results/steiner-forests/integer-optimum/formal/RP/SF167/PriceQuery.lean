import RP.SF167.TablePrice
namespace Tempo.Joint
open QCode Finset R67
open scoped Classical
noncomputable section
variable {I J : Type} {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
open R67.Price
variable {A : I → Type} [∀ i,QCode (A i)] [∀ i,DecidableEq (A i)]
    {M : ∀ i,Board (A i)} {u v : ∀ i,A i} {S : ∀ i,Finset (A i)}
    {p h : I → Bool} {s f : I → ℚ}


namespace Priced
variable (H : Priced m x M) (T : Atlas)
include H

omit [(i : I) → DecidableEq (A i)] in
theorem touched (hs : Ready m x S) (hu : Ready m x u) :
    Judge m x (fun i => (M i).hit (S i) (u i)) :=
  hs.anyOf _ (fun ⦃_ _ _⦄ r _ hv _ => H.arc r _ _ hv (hu.via r))

omit [(i : I) → DecidableEq (A i)] in
theorem signal (hs : Ready m x S) (hu : Ready m x u) :
    Judge m x (fun i => (M i).told T (S i) (u i)) := by
  have ht := hs.anyOf (fun i v =>
    ((M i).base T v).send=true ∧ (M i).notice v (u i)) (by
      intro J j y r v hv _
      exact ((H.via r).base T hv Base.send).flag.and (H.notice r _ _ hv (hu.via r)))
  apply ht.iff
  intro i
  unfold Board.told Board.send
  simp only [and_assoc]

theorem quote (hs : Ready m x S) (hu : Ready m x u) :
    Ready m x (fun i => ((M i).act T (S i) (u i)).v) := by
  have ha := hu.setMem H.eligible
  have hm := hu.setMem hs
  have ht := H.touched hs hu
  have hb := ((H.signal T hs hu).and ha).bit
  have hg (j : Price.State) := Ready.priceLookup T (H.pref.atValue hu)
    (H.cost.atValue hu) (H.part.atValue hu) hb (fun c => (c.read j).v)
  exact (hm.ite (hg .A) (ha.ite (ht.ite (hg .H) (hg .L)) (ht.ite
    (hg .X) (hg .N)))).change fun i => by
      unfold Board.act Board.state Board.kind
      split_ifs <;> rfl

theorem response (hu : Ready m x u) :
    Ready m x (fun i => ((M i).act T ((M i).choose T) (u i)).v) :=
  H.quote T (H.choose T) hu
end Priced

end
end Tempo.Joint
