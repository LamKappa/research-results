import ST.Concert
/-! A complete exchange on a valid old record. J is the full, connected
new set of links. Its internal charges are independent of these old records.
The theorem does not assume favorable responses or that the bids are positive. -/
namespace ST
open KSum Physical Deal
variable {I R M V : Type} [DecidableEq I] {g : LiveSet V I} {s : Sheet V R}
    {F J : Finset I} {m : Family I R M} {U T : Finset V} {c : R → ℝ}

theorem exchange (ok : Valid s g m) (hc : ∀ r ∈ s.rows, 0 ≤ c r)
    (nt : T.Nonempty) (en : internal g.net g.used T)
    (size : g.used.card = T.card - 1)
    (orig : Forest g.net g.used) (apart : Disjoint g.used J)
    (fresh : ∀ k ∈ m.live, Disjoint (m.spec k).keys J)
    (cover : internal g.net J U) (sub : U ⊆ T) (conn : spans g.net J U)
    (h : Join g.net g.used J F) :
    billed s g c ≤ (∑ i ∈ g.used, bid s g m c i) ∧ billed s g c ≤ potential s g m c ∧
    ∃ g' : LiveSet V I,
      Valid s g' (m.next (g.used \ F)) ∧
      g'.used ⊆ g.used ∧ Agrees g'.net g.net J ∧ Disjoint g'.used J ∧
      g'.used.card = F.card ∧ Forest g'.net (g'.used ∪ J) ∧
      internal g'.net (g'.used ∪ J) T ∧ spans g'.net (g'.used ∪ J) T ∧
      (∑ i ∈ g.used \ F, bid s g m c i) +
        potential s g' (m.next (g.used \ F)) c ≤ potential s g m c := by
  obtain ⟨p,order,paid⟩ := transaction ok hc F
  have a : Program g F m p := ⟨fun k hk => (ok.mode k hk).toShape,ok.separate,order⟩
  obtain ⟨y,o,r,f,ag,ds,sz,fo,e,v⟩ := a.execute nt en size orig apart fresh cover sub conn h
  obtain ⟨good,drop⟩ := paid y o r f
  exact ⟨bid_total ok c,bills ok hc,y,good,r.subset_old ok,ag,ds,sz,fo,e,v,drop⟩
end ST
