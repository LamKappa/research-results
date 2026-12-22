import RP.SF167.LinearCharge
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band

variable {W₁ W₂ W₃ : Finset (V × V)} {z₀ : V × V} {h₀ : Ruler g q}


theorem Ruler.wire (hq : Ruler g q) (hs : Supplied g univ W₁)
    (ha : ∀ x y,g.walk univ x y → q' x y ≤ q x y)
    (he : hq.net.RootCode W₁ x Y c) (hw : g.walk univ z x) :
    Wire g univ q' z Y (2*Y.card-1) (q z x+c) := by
  induction he generalizing z with
  | @spot x X hm =>
    rcases X.eq_empty_or_nonempty with h|h
    · subst X
      exact (Wire.zero _ _ _ _ ∅ (empty_subset _)).relax (Subset.refl _) (Nat.zero_le _)
        (by rw [add_zero];exact hq.nn ..)
    exact (hq.spend_one hw ha).relax hm (by have := card_pos.mpr h;omega) (by simp)
  | @lift x y i S c he _ ih =>
    obtain ⟨h1,h2⟩ := hq.step hs he
    rw [h2]
    exact (ih (g.walk_trans hw h1)).relax (Subset.refl _) le_rfl (by
      linarith only [hq.triangle hw h1])
  | @fork x S T c d h₁ h₂ hd ih ik =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,empty_union]
      exact (ik hw).relax (Subset.refl _) le_rfl (by linarith only [h₁.real.price])
    rcases T.eq_empty_or_nonempty with e|e
    · rw [e,union_empty]
      exact (ih hw).relax (Subset.refl _) le_rfl (by linarith only [h₂.real.price])
    have hl := ih (g.walk_self _ x)
    have hr := ik (g.walk_self _ x)
    have he := (hq.spend_one hw ha).splice (hl.both hr) (mem_singleton_self x)
    refine he.relax subset_union_right ?_ ?_
    · rw [card_union_of_disjoint hd]
      have := card_pos.mpr h
      have := card_pos.mpr e
      omega
    simp [hq.free]

theorem Ruler.connected (hq : Ruler g q) (hs : Supplied g univ W₁)
    (ha : ∀ x y,g.walk univ x y → q' x y ≤ q x y)
    (he : ∀ y ∈ Y, g.jobGraph.walk W₁ x y) :
    Wire g univ q' x Y (2*Y.card-1) (expense q W₁) := by
  obtain ⟨c,hc,h⟩ := Net.to_root (g:=hq.net) (S:=Y) (x:=x) (Subset.refl W₁) he
  exact (hq.wire hs ha h (g.walk_self _ x)).relax (Subset.refl _) le_rfl
    (by rw [hq.free,zero_add];exact hc)

theorem Ruler.nonnegative (hq : Ruler g q) (W : Finset (V × V)) : 0 ≤ expense q W :=
  hq.net.bill_nn _

theorem Ruler.reduce (hq : Ruler g q) (hs : W₁ ⊆ W₂) :
    expense q W₁ ≤ expense q W₂ := hq.net.bill_mono hs

theorem Ruler.combine (hq : Ruler g q) (W₁ W₂ : Finset (V × V)) :
    expense q (W₁ ∪ W₂) ≤ expense q W₁+expense q W₂ := hq.net.union_le ..

theorem Ruler.family {ι : Type} (hq : Ruler g q) (S : Finset ι) (w : ι → Finset (V × V)) :
    expense q (S.biUnion w) ≤ ∑ i ∈ S,expense q (w i) := hq.net.bill_family S w

end
end R67.Parcel
