import RP.SF165.Rate.Graph.JoinSpace

namespace R65.Rate.Graph
open R67 Finset Module
noncomputable section
open scoped Classical

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

def extend (A : Finset E) (d : ↥A → ℚ) (i : E) : ℚ :=
  if hi : i ∈ A then d ⟨i,hi⟩ else 0

def incident (G : Ends V E) (A : Finset E) (U : Finset V) :
    (↥A → ℚ) →ₗ[ℚ] (↥U → ℚ) where
  toFun d u := ∑ i ∈ G.cut {u.val}, extend A d i
  map_add' x y := by
    funext u
    rw [Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases h : i ∈ A <;> simp [extend,h]
  map_smul' x y := by
    funext u
    rw [Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by by_cases h : i ∈ A <;> simp [extend,h]

namespace Ends
variable {G : Ends V E} {b : E → Bit} {y : E → ℚ}

theorem live_le_busy (hx : G.Feasible b y) (hl : G.Lone b y) (hf : G.Fractional y)
    (hr : (G.joinSystem b).Rigid y) :
    (G.live y).card ≤ (G.busy b y).card := by
  have inj : Function.Injective (incident G (G.live y) (G.busy b y)) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro d hd
    have he : extend (G.live y) d = 0 := by
      apply rigid_zero hx hl hf hr
      · intro i hi; simp [extend,hi]
      intro v hv
      exact congrFun (LinearMap.mem_ker.mp hd) ⟨v,hv⟩
    rw [Submodule.mem_bot]
    funext i
    simpa [extend,i.property] using congrFun he i.val
  simpa using LinearMap.finrank_le_finrank_of_injective inj

def degSet (G : Ends V E) (A : Finset E) (x : V) := G.cut {x} ∩ A

theorem deg_sum (G : Ends V E) (A : Finset E) (B : Finset V) :
    ∑ x ∈ B,(G.degSet A x).card ≤ 2*A.card := by
  have he (x : V) : (G.degSet A x).card =
      ∑ i ∈ A, if i ∈ G.cut {x} then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    apply congrArg Finset.card
    ext
    simp [degSet,and_comm]
  simp only [he]
  rw [sum_comm]
  have hi (i : E) (_ : i ∈ A) : (∑ x ∈ B, if i ∈ G.cut {x} then (1:ℕ) else 0) ≤ 2 := by
    rw [sum_boole,Nat.cast_id]
    apply le_trans _ (card_le_two (a:=G.a i) (b:=G.b i))
    apply card_le_card
    intro v hv
    have h := (mem_filter.mp hv).2
    simp only [mem_cut,mem_singleton] at h
    simp only [mem_insert,mem_singleton]
    by_cases ha : G.a i=v
    · exact .inl ha.symm
    exact .inr ((not_not.mp (fun hb => h (iff_of_false ha hb))).symm)
  exact (sum_le_card_nsmul A _ 2 hi).trans_eq (by simp [Nat.mul_comm])

theorem cut_live {S : Finset V} (hx : G.Feasible b y) :
    ∑ i ∈ G.cut S,y i = ∑ i ∈ G.cut S ∩ G.live y,y i := by
  symm
  apply sum_subset inter_subset_left
  intro e he hn
  by_contra ne
  exact hn (mem_inter.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,cut_sub he,
    (hx.lo e).lt_of_ne (Ne.symm ne)⟩⟩)

theorem degree_lower (hx : G.Feasible b y) (hf : G.Fractional y)
    {u : V} (hu : u ∈ G.busy b y) :
    2 ≤ (G.degSet (G.live y) u).card := by
  have ht := (mem_filter.mp hu).2.2
  rw [cut_live hx] at ht
  change ∑ i ∈ G.degSet (G.live y) u,y i = 1 at ht
  by_contra! h
  have hn : (G.degSet (G.live y) u).Nonempty := by
    by_contra! he
    simp [he] at ht
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (G.degSet (G.live y) u).card = 1 by
    have hpos := card_pos.mpr hn; omega)
  have hne : i ∈ G.degSet (G.live y) u := hi.symm ▸ mem_singleton_self _
  have hlt := hf i (cut_sub (mem_inter.mp hne).1)
  rw [hi,sum_singleton] at ht
  exact hlt.ne ht

theorem degree_two (hx : G.Feasible b y) (hl : G.Lone b y) (hf : G.Fractional y)
    (hr : (G.joinSystem b).Rigid y) {u : V} (hu : u ∈ G.busy b y) :
    (G.degSet (G.live y) u).card = 2 := by
  by_contra he
  have hh := sum_lt_sum (s:=G.busy b y) (f:=fun _ => 2)
    (g:=fun x => (G.degSet (G.live y) x).card)
    (fun _ h => degree_lower hx hf h) ⟨u,hu,(degree_lower hx hf hu).lt_of_ne (Ne.symm he)⟩
  rw [sum_const,smul_eq_mul] at hh
  have hb := G.deg_sum (G.live y) (G.busy b y)
  have he' := live_le_busy hx hl hf hr
  omega

end Ends
end
end R65.Rate.Graph
