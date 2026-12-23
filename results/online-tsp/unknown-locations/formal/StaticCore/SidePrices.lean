import StaticCore.GlueJoin
namespace OnlineRTSP.Join
open Network

variable {V E : Type}
structure Estimates (p : Instance V E) (l : List E) (s : Mask V)
    (w : E → Rat) (M : Rat) (price : E → Rat) : Prop where
  nn : ∀ e, 0 ≤ price e
  bounded : ∀ e, price e ≤ M
  lower : ∀ f e, ValidSide p l s f → OnlyBridge p l s f e → price e ≤ sidePayment p l s f w
  attained : ∀ e, price e < M →
    ∃ f, ValidSide p l s f ∧ OnlyBridge p l s f e ∧ sidePayment p l s f w=price e

variable {l : List E} {w cost : E → Rat} {p : Instance V E} {s : Mask V} {M : Rat}

theorem respects {u v : Mask E} (h : ∀ i ∈ l, u i=v i) (v0 : ValidSide p l s u)
    {e : E} (one : OnlyBridge p l s u e) :
    ValidSide p l s v ∧ OnlyBridge p l s v e ∧ sidePayment p l s v w=sidePayment p l s u w := by
  refine ⟨subset_side v0 (fun i m _ => (h i m).symm),?_,?_⟩
  · intro i m e
    rw [←h i m];exact one _ m e
  · apply sumOn_congr;intro i m
    simp only [chooseOn,h i m]

theorem finite_minimum {X : Type} (xs : List X) (f : X → Rat) (n : ∀ i, 0 ≤ f i) (nm : 0 ≤ M)
    (ok : X → Prop) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ M ∧ (∀ i ∈ xs, ok i → t ≤ f i) ∧
      (t < M → ∃ i ∈ xs, ok i ∧ f i=t) := by
  classical
  induction xs with
  | nil => exact ⟨M,nm,Rat.le_refl,by simp,by intro m;grind⟩
  | cons a ls ih =>
    obtain ⟨t,g,b,k,u⟩ := ih
    by_cases e : ok a ∧ f a<t
    · refine ⟨f a,n a,by grind,?_,fun _ => ⟨a,.head _,e.1,rfl⟩⟩
      intro j m z
      rcases List.mem_cons.mp m with rfl|m
      · exact Rat.le_refl
      · exact Rat.le_trans (Rat.le_of_lt e.2) (k j m z)
    · refine ⟨t,g,b,?_,?_⟩
      · intro i m v
        rcases List.mem_cons.mp m with rfl|m
        · grind
        · exact k i m v
      · intro v
        obtain ⟨j,h,ok,eq⟩ := u v
        exact ⟨j,.tail _ h,ok,eq⟩

/-- These auxiliary prices depend on hypothetical subinstances.
    They are used only to prove the integral lower bound. -/
theorem prices_exist [DecidableEq E] (p : Instance V E) (s : Mask V)
    (nw : ∀ i ∈ l, 0 ≤ w i) (nm : 0 ≤ M) :
    ∃ cost, Estimates p l s w M cost := by
  let f := fun u => sidePayment p l s u w
  let valid := fun e u => ValidSide p l s u ∧ OnlyBridge p l s u e
  have existsP (e) := finite_minimum (allMasks l) f (fun _ => mask_nn nw _) nm (valid e)
  let q := fun i => Classical.choose (existsP i)
  have prop (i) := Classical.choose_spec (existsP i)
  refine ⟨q,fun i => (prop i).1,fun i => (prop i).2.1,?_,?_⟩
  · intro u i a b
    obtain ⟨k,m,h⟩ := masks_total l u
    obtain ⟨v,d,eq⟩ := respects (w:=w) (u:=u) (v:=k) (fun x z => (h x z).symm) a b
    rw [←eq]
    exact (prop i).2.2.1 _ m ⟨v,d⟩
  · intro e h
    obtain ⟨u,_,⟨a,b⟩,eq⟩ := (prop e).2.2.2 h
    exact ⟨u,a,b,eq⟩

def modified (p : Instance V E) (s : Mask V) (M : Rat) (price w : E → Rat) (i : E) :=
  if cross p s i then 2*M-price i else w i

theorem modified_nonneg (u : Estimates p l s w M cost)
    (nw : ∀ i ∈ l, 0 ≤ w i) (nm : 0 ≤ M) {e : E} (m : e ∈ kept p l s) :
    0 ≤ modified p s M cost w e := by
  have a := u.bounded e
  have b := nw e (kept_in p l s m)
  unfold modified;split <;> grind

theorem modified_exact (p : Instance V E) (l : List E) (c : Mask V)
    (w cost : E → Rat) (M : Rat) (f : Mask E) :
    bill (kept p l c) f (modified p c M cost w) = sidePayment p l c f w+
      sumOn (bridge p l c f) (fun i => 2*M-cost i) := by
  rw [kept,restrict_cost,bridge,sum_mask,sidePayment]
  unfold bill
  rw [←sumOn_add]
  apply sumOn_congr;intro i _
  simp only [chooseOn,touches,internal,modified,cross];grind

theorem modified_lower (odd : rhs p s=true) (u : Estimates p l s w M cost)
    (nw : ∀ i ∈ l, 0 ≤ w i) {f : Mask E} (a : ValidSide p l s f) :
    2*M ≤ bill (kept p l s) f (modified p s M cost w) := by
  rw [modified_exact]
  have pos : 0 ≤ sidePayment p l s f w := mask_nn nw _
  cases e : bridge p l s f with
  | nil => exact False.elim (crossed p l s a odd e)
  | cons i xs =>
    cases xs with
    | nil =>
      have x := u.lower f i a (unique_cross p l s e)
      change _ ≤ _+(2*M-cost i+0)
      grind
    | cons j js =>
      have bound : 0 ≤ sumOn js (fun i => 2*M-cost i) :=
        nn_sum (fun q _ => by have := u.nn q;have := u.bounded q;grind)
      have l1 := u.bounded i
      have l2 := u.bounded j
      change _ ≤ _+(2*M-cost i+(2*M-cost j+sumOn js (fun i => 2*M-cost i)))
      grind

end OnlineRTSP.Join
