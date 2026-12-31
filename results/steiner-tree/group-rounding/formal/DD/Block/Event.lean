import DD.Block.Color
namespace DD.Block
open Finset KSum Clock Price Budget Twig
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {a b c u v w : V} {t : ℝ} {B : Finset V}

structure Room (A : World V ι) (B : Finset V) (a b c : V) : Prop where
  ar : a ∈ A.U
  br : b ∈ A.U
  cr : c ∈ A.U
  sub : B ⊆ A.U
  mu : A.μ B ≤ 3
  left : 1/5 ≤ rest A B a
  mid : 1/5 ≤ rest A B b
  right : 1/5 ≤ rest A B c

theorem room2 (a0 : a ∈ A.U) (b0 : b ∈ A.U) (c0 : c ∈ A.U) (i : u ∈ A.U) (j : v ∈ A.U)
    (l : both A a u + both A a v ≤ 4/5) (m : both A b u + both A b v ≤ 4/5)
    (r : both A c u + both A c v ≤ 4/5) : Room A {u,v} a b c := by
  refine ⟨a0,b0,c0,by simp [insert_subset_iff,i,j],?_,free_two a0 l,free_two b0 m,free_two c0 r⟩
  have h := Late.rate_join A {u} {v}
  rw [A.one i,A.one j,singleton_union] at h;linarith

theorem room3 (a0 : a ∈ A.U) (b0 : b ∈ A.U) (c0 : c ∈ A.U) (i : u ∈ A.U) (j : v ∈ A.U)
    (k : w ∈ A.U) (l : both A a u + both A a v + both A a w ≤ 4/5)
    (m : both A b u + both A b v + both A b w ≤ 4/5)
    (r : both A c u + both A c v + both A c w ≤ 4/5) : Room A {u,v,w} a b c := by
  refine ⟨a0,b0,c0,by simp [insert_subset_iff,i,j,k],?_,free_three a0 l,free_three b0 m,free_three c0 r⟩
  have h := Late.rate_join A {u} {v,w}
  have s := Late.rate_join A {v} {w}
  rw [A.one i,singleton_union] at h
  rw [A.one j,A.one k,singleton_union] at s
  linarith only [h,s]

theorem light0 (u : V) (S : Finset V) : 0 ≤ lit u S := by
  rw [lit,clear];split <;> norm_num

theorem positive (d : Room A B a b c) (nt : 0 ≤ t) :
    (q t/5)^3 ≤ avg (shade A B) A.G A.x t A.U (fun S => lit a S*lit b S*lit c S) := by
  have u := shade_nn A B
  have l := lit_price d.ar d.left nt
  have m := lit_price d.br d.mid nt
  have r := lit_price d.cr d.right nt
  have z := div_nonneg (q_pos nt) (by norm_num : (0:ℝ)≤5)
  have k := (mul_le_mul l m z (z.trans l)).trans
    (associated_down (G:=A.G) u nt (clear_anti {a}) (clear_anti {b}))
  have drop : Antitone (fun S => lit a S * lit b S) := by
    intro Y X ne
    exact mul_le_mul (clear_anti _ ne) (clear_anti _ ne) (light0 _ _) (light0 _ _)
  rw [pow_succ,pow_two]
  exact (mul_le_mul k r z ((mul_nonneg z z).trans k)).trans
    (associated_down u nt drop (clear_anti {c}))

theorem measured (d : Room A B a b c) (t : ℝ) (nt : 0 ≤ t) :
    (1/125)*density 2 3 t ≤ A.mean t (event B a b c) := by
  change _ ≤ avg A.J A.G A.x t A.U (fun S =>
    unmarked B S * (lit a S * lit b S * lit c S))
  rw [condition,ite_eq_left d.sub]
  have m : p t^3 ≤ decay (mu A.J A.G A.x B) t := by
    rw [← decay_nat]
    exact decreases (by simpa [World.μ] using d.mu) nt
  have cost := mul_le_mul m (positive d nt) (pow_nonneg (div_nonneg (q_pos nt) (by norm_num)) _)
    (decay_pos ..).le
  refine (le_of_eq ?_).trans cost
  unfold density;norm_num;ring

theorem income (d : Room A B a b c) :
    1/10000 ≤ A.first (event B a b c) := by
  have h : Budget.early (fun t => (1/125)*density 2 3 t) ≤ A.first (event B a b c) :=
    Budget.compare (by fun_prop) (fixed_cont ..) (fun t l => measured d t l.1.le)
  rw [Lin.mul,bill2] at h
  linarith only [h,Price.window.2.2.1]

end
end DD.Block
