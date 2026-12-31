import DD.LLP.Solver
import DD.Round

namespace DD.LLP
open KSum Physical Finset Clock Price
variable {V E I : Type} [DecidableEq V] [DecidableEq E] [DecidableEq I]

def precision (m n : ℕ) : ℕ := 100000000000000*(m + 6*n + 1)
theorem precision_big (m n : ℕ) : 5 ≤ precision m n := by unfold precision; omega

theorem precision_error (m n : ℕ) {v : ℝ} (nn : 0 ≤ v) :
    ((m:ℝ) + 6*n)*v / precision m n ≤ (η/20)*v := by
  have large : (5:ℝ) ≤ precision m n := by exact_mod_cast precision_big m n
  rw [div_le_iff₀ (by linarith : (0:ℝ)<precision m n)]
  unfold precision η
  push_cast
  have p : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have q : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  linarith only [nn, mul_nonneg p nn, mul_nonneg q nn]

def entry (G : I → Finset V) (L : List V) (M : List I) (single : V → I)
    (w : E → ℚ) (pay : I → Finset V → Finset E) :=
  let c := fun i => gross w pay i (G i)
  let y := solver G L M single c (precision M.toFinset.card L.toFinset.card)
  DD.round M G y w pay L.toFinset L.toFinset.card

variable {H : Network V E} {r : V} {G : I → Finset V} {k : ℕ} {L : List V} {M : List I}
    {pay : I → Finset V → Finset E} {w : E → ℚ} {single : V → I} {z : I → ℚ}

omit [DecidableEq I] in
theorem whole_purchase {i : I} (ok : Serves H r (G i) (G i) (pay i (G i))) :
    spans H (pay i (G i)) (insert r (G i)) := by
  have p (v : V) (hv : v ∈ insert r (G i)) : Reach H (pay i (G i)) v r := by
    rcases mem_insert.mp hv with e|q
    · subst v;exact .refl
    obtain ⟨t,ht,m⟩ := ok v q
    have e : t = r := by simpa using ht
    exact e ▸ m
  exact fun v hv u hu => (p v hv).trans (reversePath (p u hu))

set_option maxHeartbeats 800000 in
/-- The comparison vector, comparison support, and optimum charge never
occur in entry. Any integer partition witness also qualifies as z. -/
theorem assembly (estimate : Twig.Comparison)
    (m : Complete G L M k single) (hc : ∀ e, 0 ≤ w e)
    (p : ∀ i ∈ M.toFinset, ∀ A ⊆ G i, BestBuy H r (fun e => (w e : ℝ)) (G i) A (pay i A))
    (hz : Valid M.toFinset G z L.toFinset k)
    {Q : Finset E} (hQ : spans H Q (insert r L.toFinset))
    (cheap : ((dot M.toFinset (fun i => gross w pay i (G i)) z : ℚ) : ℝ) ≤
       (1+2/3*η)*bill (fun e => (w e:ℝ)) Q) :
    spans H (entry G L M single w pay) (insert r L.toFinset) ∧
    bill (fun e => (w e:ℝ)) (entry G L M single w pay) ≤
      (beta + η)*bill (fun e => (w e:ℝ)) Q := by
  let val : E → ℝ := fun i => w i
  let c := fun i => gross w pay i (G i)
  let N := precision M.toFinset.card L.toFinset.card
  let y := solver G L M single c N
  let v := ∑ e ∈ Q, w e
  have ve : (v:ℝ) = bill val Q := by simp only [v,bill,val,Rat.cast_sum]
  have nn : ∀ i ∈ M.toFinset, 0 ≤ c i := fun _ _ => sum_nonneg fun e _ => hc e
  have upper : ∀ i ∈ M.toFinset, c i ≤ v := by
    intro i hi
    have served : Serves H r (G i) (G i) Q := by
      intro u hu
      exact ⟨r,mem_insert_self ..,hQ _ (mem_insert_of_mem (m.contained i hi hu)) _ (mem_insert_self ..)⟩
    have bound := (p i hi _ (Subset.refl _)).2 _ served
    rw [← Rat.cast_le (K:=ℝ)]
    simpa only [c,v,gross,Rat.cast_sum,bill] using bound
  obtain ⟨hy,byNum⟩ := uniform m nn hz N (precision_big _ _) v upper
  have col (i : I) (hi : i ∈ M.toFinset) := whole_purchase (p i hi _ (Subset.refl _)).1
  obtain ⟨a,b⟩ := rational_run estimate hy hc col p (le_refl _)
  refine ⟨a,b.trans ?_⟩
  have nnQ : 0 ≤ bill val Q := bill_nn (fun e => by dsimp [val]; exact_mod_cast hc e) _
  have eq : (∑ i ∈ M.toFinset, (y i : ℝ)*bill val (pay i (G i))) =
      ((dot M.toFinset c y : ℚ):ℝ) := by
    unfold dot
    rw [Rat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [c,gross,val,bill,Rat.cast_mul,Rat.cast_sum,mul_comm]
  rw [eq]
  have all : ((dot M.toFinset c y : ℚ):ℝ) ≤ ((dot M.toFinset c z : ℚ):ℝ) +
      ((M.toFinset.card:ℝ)+6*L.toFinset.card)*(v:ℝ)/N := by exact_mod_cast byNum
  rw [ve] at all
  have err : ((M.toFinset.card:ℝ)+6*L.toFinset.card) * bill val Q / N ≤ (η/20)*bill val Q :=
    precision_error _ _ nnQ
  have h0 : ((dot M.toFinset c z : ℚ):ℝ) ≤ (1+2/3*η)*bill val Q := cheap
  have h1 : ((dot M.toFinset c y : ℚ):ℝ) ≤ (1+2/3*η+η/20)*bill val Q := by
    linarith only [all,err,h0]
  refine (mul_le_mul_of_nonneg_left h1 beta_pos.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right rounding nnQ
end DD.LLP
