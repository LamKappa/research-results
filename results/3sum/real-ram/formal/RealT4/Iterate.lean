import RealT4.Progress

namespace RealT4.Det

def phases (h : ℕ) := h*factor

theorem halve (n : ℕ → ℕ) (drop : ∀ i, shrinks (n i) (n (i+1))) (i : ℕ) :
    2*n (i+factor) ≤ n i := by
  have many : ∀ k, n (i+k) ≤ n i ∧ k*n (i+k) ≤ factor*(n i - n (i+k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have he := drop (i+k)
      obtain ⟨h₀,h₁⟩ := ih
      obtain ⟨h₂,h₃⟩ := he
      rw [← Nat.add_assoc]
      refine ⟨h₂.trans h₀,?_⟩
      rw [Nat.succ_mul,show n i-n (i+k+1)=(n i-n (i+k))+(n (i+k)-n (i+k+1)) by omega,
        Nat.mul_add]
      exact Nat.add_le_add ((Nat.mul_le_mul_left k h₂).trans h₁) (h₂.trans h₃)
  obtain ⟨ha,hb⟩ := many factor
  have h : n (i+factor) ≤ n i - n (i+factor) :=
    Nat.le_of_mul_le_mul_left hb (show 0 < factor by decide)
  omega

theorem terminate (n : ℕ → ℕ) (drop : ∀ i, shrinks (n i) (n (i+1))) {h : ℕ} (hi : n 0<2^h) :
    n (phases h)=0 := by
  have hb : ∀ k, 2^k * n (phases k) ≤ n 0 := by
    intro k
    induction k with
    | zero => simp [phases]
    | succ k ih =>
      rw [pow_succ,Nat.mul_assoc,show phases (k+1)=phases k+factor from Nat.succ_mul _ _]
      exact (Nat.mul_le_mul_left _ (halve n drop _)).trans ih
  by_contra e
  have := (Nat.le_mul_of_pos_right (2^h) (Nat.pos_of_ne_zero e)).trans (hb h)
  omega

noncomputable section
open RealT4.Board RealT4.Ordered

def evolve (h : ℕ) (g : Grid) (a b : Axis) (q : Job) : ℕ → Job
  | 0 => q
  | j+1 => step h g a b (evolve h g a b q j)

def promote (r : Random.Job) : Job := (r.1,r.2.1,actual r.2.2.1,actual r.2.2.2)
def project (q : Job) : Random.Job := (q.1,q.2.1,q.2.2.1.1,q.2.2.2.1)

theorem promote_mem (g : Grid) (r : Random.Job) :
    members g (promote r).2 = window g r.2 := rfl
theorem promote_live (g : Grid) (r : Random.Job) : alive g (promote r) ↔ Random.live g r := Iff.rfl
theorem promote_good {g : Grid} {r : Random.Job} {a : Axis} (ha : Book (deltas g) a)
    (hs : Random.legal g r) : OK g a (promote r).2 :=
  ⟨⟨ha,hs.1⟩,cert_real a _ hs.2.1,cert_real a _ hs.2.2⟩

theorem progress_trans {g : Grid} {a : Axis} {x y z : Job} (p : progress g a x y)
    (q : progress g a y z) : progress g a x z :=
  ⟨q.1.trans p.1,q.2.1.trans p.2.1,q.2.2.1,q.2.2.2 ∘ p.2.2.2⟩

variable {g : Grid} {a b : Axis} {q : Job} {h : ℕ}

theorem evolves (v : OK g a q.2) (hb : Book (arms g a) b) (cap : area g < 2^h) (j : ℕ) :
    progress g a q (evolve h g a b q j) := by
  induction j with
  | zero => exact ⟨rfl,rfl,v,id⟩
  | succ j ih => exact progress_trans ih (step_ok ih.2.2.1 hb cap).1

theorem evolved_empty (v : OK g a q.2) (hb : Book (arms g a) b) (cap : area g < 2^h) :
    count g (evolve h g a b q (phases h)).2=0 := by
  let n := fun j => count g (evolve h g a b q j).2
  exact terminate n (fun j => (step_ok (evolves v hb cap j).2.2.1 hb cap).2)
    ((count_le g q.2).trans_lt cap)

theorem evolved_hit (v : OK g a q.2) (hb : Book (arms g a) b) (cap : area g < 2^h)
    (hx : alive g q) : solved g (evolve h g a b q (phases h)) := by
  have e := (evolves v hb cap (phases h)).2.2.2 hx
  rcases e with he|⟨z,hz,_⟩
  · exact he.2
  · exact (Nat.ne_of_gt (List.length_pos_of_mem hz) (evolved_empty v hb cap)).elim

def initial (g : Grid) (q : Request) := promote (Random.initial g q)
def result (h : ℕ) (g : Grid) (a b : Axis) (q : Request) :=
  Random.report g (project (evolve h g a b (initial g q) (phases h)))
def reports (h : ℕ) (g : Grid) (a b : Axis) (cs : Block) :=
  (requests g cs).map (result h g a b)

/-- Separate the final readout from the number of loop iterations. -/
theorem report_end {x : Instance} (p : Covers g x) (q : Request) (y : Job)
    (ht : y.1=q.1) (hs : localHit g q.1.1 q.2 → solved g y) :
    let r := Random.report g (project y)
    r.1=q.1.2 ∧ (r.2.1=true → found x q.1.1 r.2.2) ∧
      (localHit g q.1.1 q.2 → r.2.1=true) := by
  refine ⟨congrArg Prod.snd ht,?_,?_⟩
  · intro flag
    have hhit : val g y.2 y.2.2.1.1=y.1.1 := of_decide_eq_true flag
    exact p.actual (hhit.trans (congrArg Prod.fst ht))
  · intro exist
    exact decide_eq_true (hs exist)

theorem result_spec {x : Instance} (p : Covers g x) (ha : Book (deltas g) a)
    (hb : Book (arms g a) b) (cap : area g < 2^h) :
    Reports x (reports h g a b (C x)) := by
  apply report_cells p
  intro q hq
  have hf := path_good p.toOrderedGrid _ _ (request_iff.mp hq).2
  obtain ⟨v,he,_,hl⟩ := Random.initial_sound p.toOrderedGrid q hf
  have hs := promote_good ha v
  exact report_end p q (evolve h g a b (initial g q) (phases h))
    ((evolves hs hb cap (phases h)).1.trans he)
    (fun ex => evolved_hit hs hb cap ((promote_live _ _).mpr (hl ex)))

end
end RealT4.Det
