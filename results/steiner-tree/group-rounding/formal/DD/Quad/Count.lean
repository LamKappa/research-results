import DD.Triad
import DD.Group
namespace DD.Four
open Clock Finset
noncomputable section

def deficit (m : ℝ) := max 0 (2-m)
def surplus (m : ℝ) := max 0 (m-2)
def base (m : ℝ) := 2-surplus m+4*deficit m
theorem identity (m : ℝ) : 2+surplus m-deficit m = m := by
  unfold surplus deficit
  rcases le_total m 2 with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]; ring

set_option maxHeartbeats 500000 in
theorem positive_four (a b c d D K : ℝ) (nn : 0 ≤ K) (lo : 0 ≤ D)
    (a0 : -D ≤ a) (b0 : -D ≤ b) (c0 : -D ≤ c) (d0 : -D ≤ d)
    (a1 : a ≤ K) (b1 : b ≤ K) (c1 : c ≤ K) (d1 : d ≤ K)
    (sl : a+b+c+d+2*D ≤ K) : max 0 a+max 0 b+max 0 c+max 0 d ≤ K := by
  simp only [max_def]; split_ifs <;> linarith

variable {V I : Type} [DecidableEq V] {J : Finset I} {G : I → Finset V} {x : I → ℝ}
    {A : Finset V} {a b c d : V}
def pairs (J : Finset I) (G : I → Finset V) (x : I → ℝ) (a b c d : V) :=
  sigma J G x {a,b} + sigma J G x {a,c} + sigma J G x {a,d} +
    sigma J G x {b,c} + sigma J G x {b,d} + sigma J G x {c,d}

def trips (J : Finset I) (G : I → Finset V) (x : I → ℝ) (a b c d : V) :=
  sigma J G x {b,c,d} + sigma J G x {a,c,d} +
    sigma J G x {a,b,d} + sigma J G x {a,b,c}

set_option maxHeartbeats 1000000 in
theorem pairs_eq (h : Cover J G x A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    pairs J G x a b c d =
    4 - mu J G x {a,b,c,d} + trips J G x a b c d - sigma J G x {a,b,c,d} := by
  have e : (4:ℝ) = mu J G x {a}+mu J G x {b}+mu J G x {c}+mu J G x {d} := by
    rw [h.full _ ha,h.full _ hb,h.full _ hc,h.full _ hd]; norm_num
  rw [e]
  unfold pairs trips mu sigma
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases u : a ∈ G i <;> by_cases v : b ∈ G i <;>
    by_cases w : c ∈ G i <;> by_cases t : d ∈ G i <;>
    simp [insert_subset_iff,disjoint_insert_left,u,v,w,t]; ring

theorem triples_eq (h : Cover J G x A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    mu J G x {b,c,d}+mu J G x {a,c,d}+mu J G x {a,b,d}+mu J G x {a,b,c} =
      4+2*mu J G x {a,b,c,d}-trips J G x a b c d+2*sigma J G x {a,b,c,d} := by
  have g := pairs_eq h ha hb hc hd
  have e1 := triple_count h hb hc hd
  have e2 := triple_count h ha hc hd
  have e3 := triple_count h ha hb hd
  have e4 := triple_count h ha hb hc
  unfold pairs trips at g
  unfold trips
  unfold three at e1 e2 e3 e4
  linarith only [g,e1,e2,e3,e4]

theorem sigma_anti (h : ∀ i ∈ J, 0 ≤ x i)
    {T D : Finset V} (m : D ⊆ T) : sigma J G x T ≤ sigma J G x D := by
  refine sum_le_sum fun i hi => ?_
  by_cases q : T ⊆ G i
  · simp [q,m.trans q]
  · rw [ite_eq_right q]; split
    · exact h _ hi
    · exact le_rfl

structure Stats (m S u v w z : ℝ) : Prop where
  low : 1 ≤ m
  sum : base m ≤ S
  rows : (3-u)+(3-v)+(3-w)+(3-z) ≤ 4-2*surplus m+4*deficit m+(S-base m)
  high : deficit u+deficit v+deficit w+deficit z ≤ 4*deficit m+(S-base m)

set_option maxHeartbeats 750000 in
theorem count (h : Twig.Rates J G x A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    Stats (mu J G x {a,b,c,d}) (pairs J G x a b c d)
      (mu J G x {b,c,d}) (mu J G x {a,c,d}) (mu J G x {a,b,d}) (mu J G x {a,b,c}) := by
  let T : Finset V := {a,b,c,d}
  have st : T ⊆ A := by simp [T,insert_subset_iff,ha,hb,hc,hd]
  have g := pairs_eq h.toCover ha hb hc hd
  have e := triples_eq h.toCover ha hb hc hd
  have l : deficit (mu J G x T) ≤ sigma J G x T := by
    exact max_le (intensity_bounds h.toCover (insert_nonempty ..) st).1
      (by linarith [h.rows T st (insert_nonempty ..)])
  have p {Y : Finset V} (hy : Y ⊆ T) (ny : Y.Nonempty) :
      sigma J G x T ≤ sigma J G x Y ∧ 2-mu J G x Y ≤ sigma J G x Y ∧
        -surplus (mu J G x T) ≤ 2-mu J G x Y := by
    refine ⟨sigma_anti h.nonneg hy, by linarith [h.rows Y (hy.trans st) ny],?_⟩
    unfold surplus; linarith [h.toCover.mono hy,le_max_right 0 (mu J G x T - 2)]
  have p1 := p (Y:={b,c,d}) (by intro i hi; exact mem_insert_of_mem hi) (insert_nonempty ..)
  have p2 := p (Y:={a,c,d}) (by simp [T,insert_subset_iff]) (insert_nonempty ..)
  have p3 := p (Y:={a,b,d}) (by simp [T,insert_subset_iff]) (insert_nonempty ..)
  have p4 := p (Y:={a,b,c}) (by simp [T,insert_subset_iff]) (insert_nonempty ..)
  have id := identity (mu J G x T)
  have zero : 0 ≤ deficit (mu J G x T) := le_max_left ..
  have pos : 0 ≤ surplus (mu J G x T) := le_max_left ..
  unfold trips at g e
  have low := h.toCover.lower st (insert_nonempty ..)
  refine ⟨low,?_,?_,?_⟩
  · unfold base
    linarith only [g,p1.1,p2.1,p3.1,p4.1,l,id]
  · unfold base
    linarith only [g,e,id,l]
  · unfold base
    exact positive_four _ _ _ _ _ _ (by linarith only [g,p1.1,p2.1,p3.1,p4.1,l,id,zero])
      pos p1.2.2 p2.2.2 p3.2.2 p4.2.2
      (by linarith only [g,id,l,zero,p1.2.1,p2.1,p3.1,p4.1])
      (by linarith only [g,id,l,zero,p2.2.1,p1.1,p3.1,p4.1])
      (by linarith only [g,id,l,zero,p3.2.1,p1.1,p2.1,p4.1])
      (by linarith only [g,id,l,zero,p4.2.1,p1.1,p2.1,p3.1])
      (by linarith only [g,e,id,l])
end
end DD.Four
