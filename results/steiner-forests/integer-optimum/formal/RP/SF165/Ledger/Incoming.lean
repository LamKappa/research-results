import RP.SF165.Ledger.Early

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {U W J C : Finset V} {i j : Mask D} {d : D}
    {n b : ℕ} [prec : Era.Season.Precision]

variable [DecidableEq D] {c : Season.Scene g P F h Y T} {L : Supply.ListOf D}
    {s₀ w : Mask D → ℚ} {A : Rate.Atlas}

namespace Role

/-- Only constants valid for the actual grade are admissible. -/
structure Offered (g : Net V E D) (P : Finset E) (h : History E) (L : Supply.ListOf D)
    (n : ℕ) : Prop where
  law : Supply.Law g P h L
  big : 0 < n
  shown : L.enabled ⊆ Badge.displayed g P h n
  slim : ∀ i ∈ L.enabled,(L.packet i).items.card ≤ Supply.Grades.arity n

def exposed (c : Season.Scene g P F h Y T) (L : Supply.ListOf D) (J : Finset V) :=
  L.enabled.filter fun i => c.known i ∧ J ∈ owners g P F i

def mentioned (c : Season.Scene g P F h Y T) (L : Supply.ListOf D) (J : Finset V) :=
  (exposed c L J).biUnion fun i => (L.packet i).items

def proper (g : Net V E D) (P : Finset E) (h : History E) (i : Mask D) :=
  if (subs g P h i).card ≤ maxSubs then subs g P h i else ∅

def smaller (c : Season.Scene g P F h Y T) (L : Supply.ListOf D) (J : Finset V) :=
  (exposed c L J).biUnion (proper g P h)

def packetHit (c : Season.Scene g P F h Y T) (L : Supply.ListOf D) (J : Finset V) :=
  (g.labels P h).filter fun i => c.early i J ∧ ∃ d ∈ mentioned c L J,i d ≠ 0
def subsetHit (c : Season.Scene g P F h Y T) (L : Supply.ListOf D) (J : Finset V) :=
  (smaller c L J).filter fun i => c.early i J

theorem cover (hL : Supply.Law g P h L) (J : Finset V) :
    earlyHits c L J ⊆ packetHit c L J ∪ subsetHit c L J := by
  intro i hi
  obtain ⟨hi,he,k,hk,h₀,hn⟩ := mem_filter.mp hi
  have pick (d : D) (hd : k d ≠ 0) (hd' : i d ≠ 0) :
      k ∈ exposed c L J := by
    have hx : g.target P F d ∈ owners g P F i := owner_iff.mpr ⟨_,hd',rfl⟩
    rw [he.1,mem_singleton] at hx
    exact mem_filter.mpr ⟨hk,h₀,owner_iff.mpr ⟨d,hd,hx⟩⟩
  rcases hn with ⟨d,hd,h₁⟩|⟨hb,hs⟩
  · have ht := hd
    obtain ⟨u,_,rfl⟩ := mem_image.mp hd
    have ha := pick _ (hL.marks k hk u) h₁
    exact mem_union_left _ (mem_filter.mpr ⟨hi,he,_,mem_biUnion.mpr ⟨_,ha,ht⟩,h₁⟩)
  · obtain ⟨d,hd,hj,_⟩ := from_smaller (mem_filter.mp hs).2.1 hi he
    have ha := pick d hd hj
    exact mem_union_right _ (mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨k,ha,by rw [proper,ite_eq_left hb];exact hs⟩,he⟩)

theorem exposed_card (c : Season.Scene g P F h Y T) (ho : Offered g P h L n) (J : Finset V) :
    (exposed c L J).card ≤ c.cap J*(2*n) := by
  let f := Tickets.col (Badge.displayed g P h n) id
  have hs : exposed c L J ⊆ (c.pivot J).biUnion f := by
    intro i hi
    obtain ⟨hi,hk,hJ⟩ := mem_filter.mp hi
    obtain ⟨d,hd,h₀⟩ := c.pivots hk hJ
    exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨ho.shown hi,h₀⟩⟩
  exact (card_le_card hs).trans ((card_biUnion_le_card_mul _ _ (2*n)
    (fun d _ => Badge.exposed_small c.history ho.big d)).trans
      (Nat.mul_le_mul_right _ (c.basis J).length))

theorem mentioned_card (c : Season.Scene g P F h Y T) (ho : Offered g P h L n) (J : Finset V) :
    (mentioned c L J).card ≤ c.cap J*(2*n)*Supply.Grades.arity n :=
  (card_biUnion_le_card_mul _ _ (Supply.Grades.arity n)
    (fun i hi => ho.slim i (mem_filter.mp hi).1)).trans
      (Nat.mul_le_mul_right _ (exposed_card c ho J))

theorem sub_card (c : Season.Scene g P F h Y T) (ho : Offered g P h L n) (J : Finset V) :
    (subsetHit c L J).card ≤ c.cap J*(2*n)*maxSubs := by
  refine (card_filter_le _ _).trans ((card_biUnion_le_card_mul _ _ maxSubs ?_).trans
    (Nat.mul_le_mul_right _ (exposed_card c ho J)))
  intro i _
  unfold proper
  split
  · assumption
  · rw [card_empty]
    exact Nat.zero_le _

end Role
end
end R65.Ledger
