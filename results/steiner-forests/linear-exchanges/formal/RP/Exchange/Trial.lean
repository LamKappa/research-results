import RP.Exchange.EmptyRoot

namespace Exchange
open Finset
open scoped Classical
noncomputable section

theorem trial_arithmetic {m old now a h k q x y i z u c : ℕ}
    (hc : now+q = old+a*(m+1))
    (ha : h ≤ a) (hf : 2*k ≤ h)
    (hp : q + m*x + 2*m*i ≤ 2*m*z+k)
    (hx : y ≤ x+k+k/(4*m)) (ht : u+i = z+1)
    (hl : u+k ≤ c+h) (hu : u ≤ c+y) :
    old+2*m ≤ now+2*m*c := by
  have hb := Nat.mul_div_le k (4*m)
  nlinarith only [hc, Nat.mul_le_mul_left m ha,ha,hf,hp,hb,Nat.mul_le_mul_left m hx,
    congrArg (m*·) ht, Nat.mul_le_mul_left m hl,Nat.mul_le_mul_left m hu]

variable {d b n m s : ℕ} {ε : ℝ} {g : Diagram d b n}

theorem Family.freeArms (w : Family ε m s g) {A : Finset (Leaf d b n)}
    (hl : (g.hubs A).card ≤ s) : 3 ≤ ((touched A)ᶜ : Finset (Arm d b)).card := by
  have hd : 4 ≤ d := by have := w.degree;have := w.weight;omega
  have hs := w.size
  have hb : 2*s ≤ b := by
    rw [w.width]
    apply Nat.mul_le_mul_right
    exact (show 2 ≤ 2*d by omega).trans two_le_scale
  have ha : (touched A).card ≤ d*s := card_image_le.trans
    ((g.contact_count A).trans (Nat.mul_le_mul_left _ hl))
  rw [card_compl,arm_size]
  have hdb := Nat.mul_le_mul_left d hb
  rw [mul_left_comm d 2] at hdb
  have := Nat.le_mul_of_pos_right d hs
  omega

def trial (m : ℕ) (g : Diagram d b n) (R : Finset (Old d b n)) (A : Finset (Leaf d b n))
    (K : Finset (Vertex d b n × Vertex d b n)) :=
  fee m R A + 2*m*(chargeCount R A g K + K.card)

theorem Family.trial_bound (w : Family ε m s g) (R : Finset (Old d b n))
    (A : Finset (Leaf d b n)) (K : Finset (Vertex d b n × Vertex d b n))
    (hs : (g.hubs A).card ≤ s) :
    before m d b n + 2*m ≤ trial m g R A K := by
  have hh := (card_le_card (g.hubs_active A)).trans hs
  have hu := g.repetitions (g.active A) w.exp hh
  have h := missing_arms R (g.active A)
  have hw : (tags R (g.active A)).card ≤ (paidArms R (g.active A)).card +
      (g.hubs (g.active A)).card + (g.hubs (g.active A)).card/(4*m) := by omega
  exact trial_arithmetic (charges _ _ _ w.weight)
    (card_le_card (g.active_sub A)) (g.multiple A)
    (roots_paid _ R _ w.weight (w.freeArms hh) g) hw (tag_balance R)
    (penalty_rank R A g K) (penalty_active R A g K)

theorem same_marked (g : Diagram d b n) (R : Finset (Old d b n)) (A : Finset (Leaf d b n))
    {x y : Leaf d b n} (h : g.route R A (terminal x) (terminal y)) :
    markedClass R A g ∅ x = markedClass R A g ∅ y := by
  have hr : ∀ u v, g.route R A u v →
      (augmented g.graph).Reach (granted (tagSet R A) ∅) u v := by
    intro u v hu
    induction hu with
    | refl => exact .refl
    | snoc _ he ih =>
      obtain ⟨e,ha,hx⟩ := he
      exact ih.snoc ⟨Sum.inl e,is_on.mpr (mem_listed.mpr ha),hx⟩
  ext v
  exact ⟨fun hv => Research.PhysicalGraph.Reach.trans _ (hr _ _ (g.reverse h)) hv,
    fun hv => Research.PhysicalGraph.Reach.trans _ (hr _ _ h) hv⟩

theorem Family.trial_old (w : Family ε m s g) :
    trial m g ∅ ∅ ∅ = before m d b n + 2*m := by
  have he : chargeCount ∅ ∅ g ∅ ≤ 1 := by
    have h := image_mono_map (univ : Finset (Leaf d b n)) (fun _ => ())
      (markedClass ∅ ∅ g ∅) (fun x y _ => same_marked _ _ _ (g.old_all x y))
    exact h.trans ((card_le_univ _).trans_eq (by simp))
  apply le_antisymm _ (w.trial_bound _ _ _ (by simp [Diagram.hubs]))
  rw [trial,price_T m w.weight,card_empty,add_zero]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ he).trans_eq (mul_one _)) _

theorem trial_star (m : ℕ) (g : Diagram d b n) :
    trial m g univ univ ∅ ≤ d*b*(n+2)*(m+1) + 2*m*(2*d*b) := by
  have he : chargeCount univ univ g ∅ ≤ 2*d*b := by
    have h := image_mono_map univ g.supplier (markedClass univ univ g ∅)
      (fun x y h => same_marked g _ _ (g.all_stars ⟨x,y,rfl,rfl,h⟩))
    exact h.trans ((card_le_univ _).trans_eq hub_size)
  rw [trial,price_F,card_empty,add_zero]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _

theorem trial_empty (m : ℕ) (g : Diagram d b n) :
    trial m g univ ∅ ∅ = 2*m*(d*b*(n+2)) := by
  have hi : Function.Injective (markedClass univ ∅ g ∅) := by
    intro x y h
    have hh : (augmented g.graph).Reach (granted (tagSet univ ∅) ∅) (terminal x) (terminal y) := by
      change terminal y ∈ markedClass univ ∅ g ∅ x
      rw [h]
      exact .refl
    have hq := Research.PhysicalGraph.Reach.eq_or_touches _ hh
    rcases hq with h'|⟨⟨z,e,he,_⟩,_⟩
    · have hl := Option.some.inj (Sum.inl.inj h')
      exact Prod.ext (congrArg (fun e : Old d b n => e.1) hl)
        (Sum.inr.inj (congrArg (fun e : Old d b n => e.2) hl))
    rcases e with (p|t)|e <;> simp [granted,tagSet] at he
  have h0 : fee m (univ : Finset (Old d b n)) ∅ = 0 := by
    simp [fee,bill,Fintype.sum_sum_type]
  rw [trial,h0,chargeCount,card_image_of_injective _ hi,card_univ,leaf_size]
  simp

theorem Family.trial_profit (w : Family ε m s g) :
    trial m g ∅ ∅ ∅ < trial m g univ ∅ ∅ := by
  rw [w.trial_old,trial_empty,before]
  have ht := w.size.trans_le w.large_b
  have hd : 4 ≤ d := by have := w.weight;have := w.degree;omega
  have hl : 2 < d*b := (show 2 < d by omega).trans_le (Nat.le_mul_of_pos_right _ ht)
  have hh := Nat.mul_lt_mul_of_pos_right hl (show 0 < m by have := w.weight;omega)
  nlinarith only [hh]

end
end Exchange
