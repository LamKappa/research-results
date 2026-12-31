import DD.Block.Exit
import DD.Block.Settle

namespace DD.Block
open Price Clock Budget Twig Early Weave Reduce Finset KSum Tile
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {t : BTree V} {R w b : ℝ}

theorem funded_tree (M : Nominal) (A : World V ι) (R : ℝ) (m : A.Region t)
    (inn : Inner t) (w0 : 0 ≤ w) (limit : 10*b ≤ 3*(w+t.near)) (v : V) :
    Sufficient A R t w v b (Weave.table A) := by
  intro p d
  have entry := plain_tree M d R t m w b w0 zero (zero_ok ..)
  obtain ⟨k,f,c,s,_,e,u⟩ := entry
  have kk := e rfl
  subst k
  obtain ⟨g,rfl⟩ := s.tail
  have r := recovery A g v b
  have cost := root_base m inn d w0 limit
  have extra := surcharge m inn w0
  change 0 ≤ decideAt A (Weave.table A) p t w b - allowance A p t w b zero -
    penny*(t.cost+w)+A.first f + pending ⟨t,w⟩ 0 at u
  unfold marginCost
  rw [penny] at u
  linarith only [u,r,cost,extra]

theorem target (M : Nominal) : Weave.Target := by
  intro V ι _ A R t m inn w w0 v _ b _ small _
  exact ⟨Weave.table A, all_funded A R, funded_tree M A R m inn w0 small v⟩

theorem compare (M : Nominal) : Twig.Comparison := Weave.comparison (target M)
end
end DD.Block
