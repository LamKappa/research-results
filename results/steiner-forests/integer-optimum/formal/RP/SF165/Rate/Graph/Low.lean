import RP.SF165.Rate.Graph.Force
import RP.SF165.Rate.Graph.Conflict

/-! A low-weight unchosen port cannot be isolated by two requested
edges in a block that contains any high edge. The only possible conflict
requires opposite-side witnesses at different ports. -/
namespace R65.Rate.Graph.Zone
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
 [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e i j k : E}
 {Z : Zone G h} {r : Bool} {S : Finset V} {p : Bool → E} {W : Submodule Bit M}

theorem at_most_pair (c : Code G v) (hp : Z.Order p) (hi : i ∈ Z.ports r) (hn : p r ≠ i)
    (he : e ∈ Z.ports r) (hne : e ≠ i) : p r=e := by
  have ha := port_diff c hi (hp r) (Ne.symm hn)
  have hb := port_diff c hi he (Ne.symm hne)
  exact c.unique (add_left_cancel (ha.trans hb.symm))

def Task (Z : Zone G h) (p : Bool → E) (r : Bool) (j e : E) :=
  ∀ (f : Bool → E) (u : E → ℤ), Z.Stream f u → f r=p r → f (!r)=j → Full u e

theorem assign_task (c : Code G v) (hp : Z.Order p) (hi : i ∈ Z.ports r)
    (hl : v i ∉ W) (hn : p r ≠ i) (he : Z.Eligible v W p e) :
    (∀ j,Z.Task p r j e) ∨
    ∃ j X,Z.Isolated (!r) j X ∧ (Z.along X).card=2 ∧ e ∈ Z.along X ∧ Z.Task p r j e := by
  rcases he with ha|⟨s,j,X,hj,hX,hw,hm⟩
  · exact .inl fun _ _ _ hu _ _ => ha.used c hu
  by_cases hs : s=r
  · subst s
    have hne : j ≠ i := by
      intro hji; subst j
      exact hj.2.elim hl hn
    have ht := at_most_pair c hp hi hn hj.1 hne
    exact .inl fun _ _ _ hu h _ => hX.used hu (h.trans ht) hw hm
  have ht : s = !r := by cases s <;> cases r <;> simp_all
  subst s
  exact .inr ⟨j,X,hX,hw,hm,fun _ _ hu _ hj' => hX.used hu hj' hw hm⟩

theorem no_both [Fintype V] (c : Code G v) (hp : Z.Order p) (hs : Z.Isolated r i S)
    (hn : p r ≠ i) {a b : E} (he : Z.along S = {a,b}) (hd : a ≠ b)
    (hj : j ∈ Z.ports (!r)) (ha : Z.Task p r j a) (hb : Z.Task p r j b) : False := by
  let t := Function.update p (!r) j
  have ho : Z.Order t := hp.assign hj
  obtain ⟨u,hu⟩ := stream_exists c ho
  have hf : t r=p r := Function.update_of_ne (by cases r <;> decide : r ≠ !r) .. 
  have hg : t (!r)=j := Function.update_self ..
  exact hs.limited hu (hf.symm ▸ hn) hd he (ha t u hu hf hg) (hb t u hu hf hg)

theorem low_impossible [Fintype V] (c : Code G v) (hp : Z.Order p) (hs : Z.Isolated r i S)
    (hl : v i ∉ W) (hn : p r ≠ i) (ht : (Z.along S).card=2)
    (hu : ∀ a ∈ Z.along S,Z.Eligible v W p a)
    (high : ∃ e,Z.High e) : False := by
  obtain ⟨e,hE⟩ := high
  obtain ⟨a,b,hne,he⟩ := card_eq_two.mp ht
  have ha := assign_task c hp hs.one.1 hl hn (hu a (by rw [he]; simp))
  have hb := assign_task c hp hs.one.1 hl hn (hu b (by rw [he]; simp))
  rcases ha with ha|⟨j,X,hx,h₁,h₂,h₃⟩ <;>
    rcases hb with hb|⟨k,Y,hy,g₁,g₂,g₃⟩
  · exact no_both c hp hs hn he hne (hp (!r)) (ha _) (hb _)
  · exact no_both c hp hs hn he hne hy.one.1 (ha _) g₃
  · exact no_both c hp hs hn he hne hx.one.1 h₃ (hb _)
  by_cases eq : j=k
  · subst k; exact no_both c hp hs hn he hne hx.one.1 h₃ g₃
  exact conflict c hs he hne hx hy eq h₁ g₁ h₂ g₂ hE

end
end R65.Rate.Graph.Zone
