import DD.Group
import DD.Rational
/-! Group LP bridge. These theorems isolate the remaining per-tree
inequality. The cost comparison is with arbitrary physical group columns,
not necessarily pairwise disjoint or on the same comparison tree. -/
namespace DD
open KSum Physical Finset Clock

variable {V E I : Type} [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {G : Network V E} {r : V} {U : Finset V} {body : I → Finset V}
    {c : E → ℝ} {k : ℕ} {F : I → Finset E} {idx : List I}

theorem apply_prices {x : I → ℝ} (estimate : Twig.Comparison)
    (h : Valid idx.toFinset body x U k) (hc : ∀ i, 0 ≤ c i)
    (col : ∀ i ∈ idx.toFinset, spans G (F i) (insert r (body i)))
    {pay : I → Finset V → Finset E}
    (best : ∀ i ∈ idx.toFinset, ∀ A ⊆ body i, BestBuy G r c (body i) A (pay i A))
    {n : ℕ} (enough : U.card ≤ n) :
    let l := Clock.run idx body x (charge c pay) n U
    spans G (bought pay l) (insert r U) ∧
      bill c (bought pay l) ≤ beta * ∑ i ∈ idx.toFinset, x i * bill c (F i) ∧
      l.length ≤ n := by
  have ec : ∀ i ∈ idx.toFinset, charge c pay i ∅ = 0 :=
    fun i hi => charge_empty hc (best i hi _ (empty_subset _))
  obtain ⟨st,bc,len⟩ := round_spec (r:=r) (pay:=pay) idx h.toCover h.inU ec hc
    (fun i hi A a => ⟨(best i hi A a).1,le_rfl⟩) n enough
  refine ⟨st, bc.trans ?_,len⟩
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm beta]
  exact mul_le_mul_of_nonneg_left (group_bound h hc estimate hi (best i hi) (col i hi))
    (h.nonneg i hi)

omit [DecidableEq I] in
theorem buy_exists [Fintype E] {T A : Finset V} {H : Finset E}
    (sp : spans G H (insert r T)) (s : A ⊆ T) (c : E → ℝ) :
    ∃ Q, BestBuy G r c T A Q := by
  classical
  let options := (univ : Finset E).powerset.filter (Serves G r T A)
  have ok : Serves G r T A H :=
    fun v hv => ⟨r,mem_insert_self ..,sp v (mem_insert_of_mem (s hv)) _ (mem_insert_self ..)⟩
  have ne : options.Nonempty := ⟨H,by simp [options,ok]⟩
  obtain ⟨Q,q,min⟩ := exists_min_image options (bill c) ne
  exact ⟨Q,(mem_filter.mp q).2, fun A ha => min A (by simp [options,ha])⟩

theorem any_vector [Fintype E] {x : I → ℝ} (estimate : Twig.Comparison)
    (h : Valid idx.toFinset body x U k) (hc : ∀ i, 0 ≤ c i)
    (col : ∀ i ∈ idx.toFinset, spans G (F i) (insert r (body i))) :
    ∃ P, Tree G (insert r U) P ∧
      bill c P ≤ beta * ∑ i ∈ idx.toFinset, x i * bill c (F i) := by
  classical
  have ex (i : I) (A : Finset V) : ∃ Q : Finset E, i ∈ idx.toFinset →
      A ⊆ body i → BestBuy G r c (body i) A Q := by
    by_cases a : i ∈ idx.toFinset ∧ A ⊆ body i
    · obtain ⟨Q,w⟩ := buy_exists (col i a.1) a.2 c
      exact ⟨Q,fun _ _ => w⟩
    · exact ⟨∅,fun m s => (a ⟨m,s⟩).elim⟩
  let pay i A := Classical.choose (ex i A)
  have good : ∀ i ∈ idx.toFinset, ∀ A ⊆ body i, BestBuy G r c (body i) A (pay i A) :=
    fun i m A s => Classical.choose_spec (ex i A) m s
  obtain ⟨p,b,_⟩ := apply_prices estimate h hc col good (le_refl _)
  obtain ⟨Q,sub,tr⟩ := prune_tree p
  exact ⟨Q,tr,le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hc i)) b⟩

def gross (w : E → ℚ) (pay : I → Finset V → Finset E) (i : I) (A : Finset V) :=
  ∑ e ∈ pay i A, w e

def round (idx : List I) (body : I → Finset V) (x : I → ℚ) (w : E → ℚ)
    (pay : I → Finset V → Finset E) (U : Finset V) (n : ℕ) :=
  bought pay (Clock.run idx body x (gross w pay) n U)

theorem rational_run {x : I → ℚ} {w : E → ℚ} (estimate : Twig.Comparison)
    (h : Valid idx.toFinset body x U k) (hc : ∀ i, 0 ≤ w i)
    (col : ∀ i ∈ idx.toFinset, spans G (F i) (insert r (body i)))
    {pay : I → Finset V → Finset E}
    (best : ∀ i ∈ idx.toFinset, ∀ A ⊆ body i, BestBuy G r (fun e => (w e : ℝ)) (body i) A (pay i A))
    {n : ℕ} (enough : U.card ≤ n) :
    let P := round idx body x w pay U n
    spans G P (insert r U) ∧
      bill (fun e => (w e : ℝ)) P ≤ beta *
        ∑ i ∈ idx.toFinset, (x i : ℝ) * bill (fun e => (w e : ℝ)) (F i) := by
  have p := apply_prices estimate (cast_valid _ _ _ _ h)
    (c:=fun e => (w e : ℝ)) (fun i => by exact_mod_cast hc i) col best enough
  have a : charge (fun e => (w e : ℝ)) pay = fun i A => (gross w pay i A : ℝ) := by
    funext i A; simp [charge,gross,bill,Rat.cast_sum]
  dsimp only at p
  rw [a,cast_run] at p
  exact ⟨p.1,p.2.1⟩
end DD
