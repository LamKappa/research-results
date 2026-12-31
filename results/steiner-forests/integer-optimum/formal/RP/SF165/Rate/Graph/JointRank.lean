import RP.SF165.Rate.Graph.Position

/-! C18 corrected rank bound. A request outside both designated classes
is admitted only by the separate four-port bound. For this joint bound
the same W quotient class may not occur twice in the representative set. -/
namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e i : E}
  {Z : Zone G h} {A : Finset E} {W : Submodule Bit M}

def Strong (G : Ends V E) (h e : E) := ∃ Z : Zone G h,Z.High e
def shares (G : Ends V E) (h e : E) : ℕ := if Strong G h e then 2 else 1
abbrev Selection (G : Ends V E) (h : E) := Zone G h → Bool → E

def Admissible (G : Ends V E) (h : E) (v : E → M) (W : Submodule Bit M)
    (p : Selection G h) (e : E) := ∃ Z : Zone G h,Z.Eligible v W (p Z) e

theorem eq_zone {D : Zone G h} (a : e ∈ Z.inside) (b : e ∈ D.inside) : Z=D :=
  Zone.eq_of_shared (Zone.mem_inside.mp a).2.1 (Zone.mem_inside.mp b).2.1

theorem Zone.High.inner (ha : Z.High e) : e ∈ Z.inside := by
  obtain ⟨_,_,_,he⟩ := ha
  exact (mem_along.mp he).1

theorem Zone.Eligible.inner {p : Bool → E} (ha : Z.Eligible v W p e) : e ∈ Z.inside := by
  rcases ha with h|⟨_,_,_,_,_,_,h⟩
  · exact h.inner
  exact (mem_along.mp h).1

theorem strong_iff (hi : e ∈ Z.inside) : Strong G h e ↔ Z.High e := by
  constructor
  · rintro ⟨D,h⟩
    exact (eq_zone hi h.inner).symm ▸ h
  exact fun h => ⟨Z,h⟩

theorem marked_sum (ha : A ⊆ Z.inside) :
    (∑ e ∈ A,shares G h e) + (Z.small A).card = 2*A.card := by
  have h₁ : (Z.small A).card = ∑ e ∈ A,if ¬Z.High e then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id];rfl
  rw [h₁,← sum_add_distrib]
  have he : 2*A.card=∑ _ ∈ A,(2:ℕ) := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
  rw [he]
  apply sum_congr rfl
  intro e he
  by_cases hu : Z.High e <;> simp [shares,strong_iff (ha he),hu]

variable [Fintype V] [FiniteDimensional Bit M] {p : Selection G h}

theorem joint_rank (c : Code G v) (hw : v h ∈ W) (hp : ∀ Z : Zone G h,Z.Order (p Z))
    (hv : ∀ e ∈ A,v e ∉ whole v h) (hd : Set.InjOn (W.mkQ ∘ v) A)
    (ha : ∀ e ∈ A,Admissible G h v W p e) :
    (∑ e ∈ A,shares G h e) ≤ 4*qr v (whole v h) A := by
  apply gather c h _ hv
  intro Z B hb hi
  by_cases hg : ∃ e,Z.High e
  · have hu (e) (he : e ∈ B) : Z.Eligible v W (p Z) e := by
      obtain ⟨D,he'⟩ := ha e (hb he)
      have eq := eq_zone (hi he) he'.inner
      subst D;exact he'
    have ht := Zone.total_position c hw (hp Z) hi (hd.mono hb) hu hg
      (fun _ he => hv _ (hb he))
    have hm := marked_sum hi
    rcases Zone.local_dim c hi with hq|hq
    · omega
    have hu : 8*(B.card+1) ≤ 8*qr v (Z.far v) B + (4*B.card + 2*(Z.small B).card + 8) := by
      apply le_trans (Nat.mul_le_mul_left 8 hq)
      rw [Nat.mul_add]
      exact Nat.add_le_add_left ht _
    omega
  have he : ∑ e ∈ B,shares G h e = B.card := by
    have aux (e) (he : e ∈ B) : shares G h e = 1 := by
      unfold shares
      exact ite_eq_right (fun h => hg ⟨_,(strong_iff (hi he)).mp h⟩)
    rw [sum_congr (rfl : B=B) (g:=fun _ => 1) aux,sum_const,smul_eq_mul,mul_one]
  rw [he]
  exact Zone.quarter c hi (fun _ he => hv _ (hb he))

theorem corrected (c : Code G v) (hw : v h ∈ W) (hp : ∀ Z : Zone G h,Z.Order (p Z))
    (hv : ∀ e ∈ A,v e ∉ whole v h) (hd : Set.InjOn (W.mkQ ∘ v) A)
    (ha : ∀ e ∈ A,Admissible G h v W p e) :
    2*(A.filter (Strong G h)).card + (A.filter (fun e => ¬Strong G h e)).card ≤
      4*qr v (whole v h) A := by
  have ht := joint_rank c hw hp hv hd ha
  unfold shares at ht
  rw [sum_ite] at ht
  simpa [Nat.mul_comm] using ht

end
end R65.Rate.Graph
