import RP.SF85.BadgeSale
import RP.SF85.SheetGraph
namespace R85.Badge
open Finset R85
open Tickets (Page)
variable {V E D : Type} [Fintype D] [DecidableEq D] [QCode D]
  [Fintype V] [DecidableEq V] [DecidableEq E]
  {g : Net V E D} {P F : Finset E} {h : History E} {t n : ℕ}
  {i j : Mask D} {d : D} {A : Finset D} {S U L : Finset (Mask D)}
  {z : Page (Mask D) D}


theorem offered (hh : g.Progress P g.cost h) (ht : 0<t) (hn : 0<n) (hz : z ∈ sheets g P h t n)
    (hb : Port.Resolves A (L.biUnion (wanted g P h t)))
    (hs : S ⊆ available g P h t n z)
    (h0 : ∀ i ∈ S,∀ j ∈ A,i j=0)
    (hw : ∀ d ∈ A ∪ S.biUnion (buyers g P h t n z),
      g.walk (P ∪ F) (g.ask d).1 (g.ask d).2) :
    Bid.Auth g P (wanted g P h t)
      (Port.onNames F (A ∪ S.biUnion (buyers g P h t n z)) (L ∪ S)) := by
  have hx := ((submitted hh ht hn).2.2.2 _ hz).2.2 A _ hb _ hs h0
  apply Bid.true_mark _ hw
  rw [union_biUnion]
  exact hx

omit [QCode D] in
omit [DecidableEq D] in
theorem only_main (hx : 1 < g.x P h i) (t : ℕ) : wanted g P h t i={i} := by
  rw [wanted,ite_eq_right (fun h => hx.not_ge h.1)]

omit [QCode D] in
omit [DecidableEq D] in
theorem heads (h₁ : ∀ i ∈ S,1 < g.x P h i) (t : ℕ) :
    S.biUnion (wanted g P h t)=S := by
  ext j
  rw [mem_biUnion]
  constructor
  · rintro ⟨i,hi,hj⟩
    rw [only_main (h₁ i hi),mem_singleton] at hj
    exact hj.symm ▸ hi
  exact fun hj => ⟨_,hj,wanted_main _⟩

omit [QCode D] in
theorem priority {a : Mask D → D}
    (hh : g.Progress P g.cost h)
    (hb : Port.Resolves A (L.biUnion (wanted g P h t)))
    (hs : S ⊆ g.labels P h)
    (hp : ∀ i ∈ S,1 < g.x P h i) (ha : ∀ i ∈ S,i (a i) ≠ 0)
    (h0 : ∀ i ∈ S,∀ j ∈ A,i j=0)
    (hw : ∀ d ∈ A ∪ S.image a, g.walk (P ∪ F) (g.ask d).1 (g.ask d).2) :
    Bid.Auth g P (wanted g P h t) (Port.onNames F (A ∪ S.image a) (L ∪ S)) := by
  apply Bid.true_mark _ hw
  rw [union_biUnion,heads hp]
  apply hb.optional _ Subset.rfl
  intro i hi
  refine ⟨ha i hi,h0 i hi,?_⟩
  intro j hj hne
  by_contra h
  exact hne (Net.exclusive hh (hs hi) (hs hj) (hp i hi) (hp j hj) h (ha j hj))

omit [QCode D] in
theorem group {I : Type} [DecidableEq I] (b : I → Bid E D) (Z : Finset I)
    (ht : ∀ i ∈ Z,Bid.Auth g P (wanted g P h t) (b i)) :
    let x := Bid.secure b Z
    x.buy = Z.biUnion (fun i => (b i).buy) ∧
    Bid.certified g P x ∧
    Bid.certified g P (x.narrow (x.claim.biUnion (wanted g P h t))) ∧
    g.bill x.buy ≤ ∑ i ∈ Z,g.bill (b i).buy := by
  intro x
  have h := Bid.auth_batch b Z ht (fun _ _ h => wanted_sub h)
  exact ⟨rfl,h.basic (fun _ => wanted_main _),h.cert,Bid.pool_bound b Z g⟩

end R85.Badge
