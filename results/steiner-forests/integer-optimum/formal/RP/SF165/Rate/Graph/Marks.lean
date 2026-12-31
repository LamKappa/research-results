import RP.SF165.Rate.Graph.Low

/-! Port charges are doubled to keep (5) entirely integral. A singleton
is charged four, a protected pair two each and a free pair three and one. -/
namespace R65.Rate.Graph.Zone
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e i j : E}
  {Z : Zone G h} {r : Bool} {S : Finset V} {p : Bool → E} {W : Submodule Bit M}

def mark (v : E → M) (W : Submodule Bit M) (h : E) (p : Bool → E) (r : Bool) (i : E) :=
  if i=h then 4 else if v i ∈ W then 2 else if i=p r then 3 else 1

def toll (Z : Zone G h) (v : E → M) (W : Submodule Bit M)
    (p : Bool → E) (r : Bool) (S : Finset V) :=
  ∑ i ∈ Z.attached r S,mark v W h p r i

omit [DecidableEq E] [Fintype E] in
theorem partners (hw : v h ∈ W) (he : v i+v j=v h) :
    v i ∈ W ↔ v j ∈ W := by
  constructor
  · intro hi
    have ht := W.add_mem hi hw
    rwa [← he,add_self_cancel] at ht
  intro hj
  have ht := W.add_mem hw hj
  rwa [← he,add_assoc,bits_add,add_zero] at ht

theorem mark_total (c : Code G v) (hw : v h ∈ W) (hp : Z.Order p) (r : Bool) :
    ∑ i ∈ Z.ports r,mark v W h p r i = 4 := by
  by_cases ht : p r=h
  · rw [port_h (ht ▸ hp r),sum_singleton];simp [mark]
  obtain ⟨j,hj,he,hs⟩ := port_partner c (hp r) ht
  have hne := (c.buddy_sep hs).2.1
  rw [he,sum_pair hj]
  have hx := partners hw hs
  by_cases h₀ : v (p r) ∈ W
  · simp [mark,ht,hne,h₀,hx.mp h₀]
  simp [mark,ht,hne,h₀,hx.not.mp h₀,Ne.symm hj]

theorem toll_full (c : Code G v) (hw : v h ∈ W) (hp : Z.Order p)
    (he : Z.attached r S=Z.ports r) :
    Z.toll v W p r S=4 := by rw [toll,he,mark_total c hw hp]

theorem Half.toll_pos (hi : Z.Half r S i) (v : E → M) (W : Submodule Bit M) (p : Bool → E) :
    1 ≤ Z.toll v W p r S := by
  rw [toll,hi.2.2,sum_singleton,mark]
  split_ifs <;> omega

theorem Isolated.unprotected (c : Code G v) (hi : Z.Isolated r i S)
    (ht : (Z.along S).card = 2) (hd : Set.InjOn (W.mkQ ∘ v) (Z.along S)) :
    v i ∉ W := by
  intro hm
  obtain ⟨a,b,hn,he⟩ := card_eq_two.mp ht
  have hl := hi.label c
  rw [he,sum_pair hn] at hl
  have h₁ : W.mkQ (v a) + W.mkQ (v b) = 0 := by
    rw [← map_add,hl,mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hm
  exact hn (hd (by rw [he];simp) (by rw [he];simp) (opposite.mp h₁))

theorem Isolated.toll_three [Fintype V] (c : Code G v) (hp : Z.Order p)
    (hi : Z.Isolated r i S) (ht : (Z.along S).card = 2)
    (hd : Set.InjOn (W.mkQ ∘ v) (Z.along S))
    (hu : ∀ e ∈ Z.along S,Z.Eligible v W p e) (hg : ∃ e,Z.High e) :
    Z.toll v W p r S = 3 := by
  have hl := hi.unprotected c ht hd
  have he : p r=i := by
    by_contra hn
    exact low_impossible c hp hi hl hn ht hu hg
  rw [toll,hi.one.2.2,sum_singleton,mark,ite_eq_right hi.one.2.1,
    ite_eq_right hl,ite_eq_left he.symm]

end
end R65.Rate.Graph.Zone
