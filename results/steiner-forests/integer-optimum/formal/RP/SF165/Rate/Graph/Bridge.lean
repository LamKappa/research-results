import RP.SF165.Rate.Graph.Separation
namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e i j : E}
  {Z : Zone G h} {r : Bool} {S : Finset V}

def Bridge (Z : Zone G h) (v : E → M) (e : E) := e ∈ Z.inside ∧ v e ∈ whole v h

theorem port_diff (c : Code G v) (hi : i ∈ Z.ports r) (hj : j ∈ Z.ports r)
    (hne : i ≠ j) : v i+v j=v h := by
  have hi' : i ≠ h := by
    intro he
    subst i
    rw [port_h hi,mem_singleton] at hj
    exact hne hj.symm
  obtain ⟨k,_,he,hk⟩ := port_partner c hi hi'
  have eq := (mem_insert.mp (he ▸ hj)).resolve_left (Ne.symm hne)
  rw [mem_singleton] at eq
  rw [eq,hk]

theorem bridge_pair (c : Code G v) (hu : Z.Bridge v e) :
    ∃ i ∈ Z.ports false, ∃ j ∈ Z.ports true, i ≠ h ∧ j ≠ h ∧ v e = v i+v j := by
  obtain ⟨X,hX,hx⟩ := (bridge_iff c hu.1).mp hu.2
  obtain ⟨i,j,hi,hj,he⟩ := bridge_sides c hX hx
  exact ⟨i,hi.1,j,hj.1,hi.2.1,hj.2.1,he⟩

theorem bridge_unique (c : Code G v) (ha : Z.Bridge v i) (hb : Z.Bridge v j) : i=j := by
  obtain ⟨l,hl,r,hr,_,_,hi⟩ := bridge_pair c ha
  obtain ⟨l',hl',r',hr',_,_,hj⟩ := bridge_pair c hb
  have a : v l+v l'=0 ∨ v l+v l'=v h := by
    by_cases he : l=l'
    · exact .inl (opposite.mpr (congrArg v he))
    exact .inr (port_diff c hl hl' he)
  have b : v r+v r'=0 ∨ v r+v r'=v h := by
    by_cases he : r=r'
    · exact .inl (opposite.mpr (congrArg v he))
    exact .inr (port_diff c hr hr' he)
  have d : v i+v j = 0 ∨ v i+v j = v h := by
    rw [hi,hj,add_add_add_comm]
    rcases a with a|a <;> rcases b with b|b <;> simp [a,b,bits_add]
  rcases d with ht|ht
  · exact c.unique (opposite.mp ht)
  exact (inside_not c ha.1 (mem_rim.mpr (.inr ⟨j,ht⟩))).elim

theorem no_single_remainder (c : Code G v) (hg : Z.Bridge v e)
    (hs : 2 ≤ (Z.along S).card) :
    2 ≤ ((Z.along S).erase e).card := by
  by_cases he : e ∈ Z.along S
  · have h₂ : 3 ≤ (Z.along S).card := by
      by_contra! hbad
      obtain ⟨i,hi⟩ := card_eq_one.mp (show ((Z.along S).erase e).card = 1 by
        rw [card_erase_of_mem he]; omega)
      have hn : i ∈ (Z.along S).erase e := by rw [hi];simp
      obtain ⟨hne,hm⟩ := mem_erase.mp hn
      have ht := Z.local_span c S
      rw [← sum_erase_add _ _ he,hi,sum_singleton] at ht
      have hu := (whole v h).add_mem ht hg.2
      rw [add_assoc,bits_add,add_zero] at hu
      exact hne (bridge_unique c ⟨(mem_along.mp hm).1,hu⟩ hg)
    rw [card_erase_of_mem he];omega
  rwa [erase_eq_of_notMem he]

end
end R65.Rate.Graph.Zone
