import DD.Scale.Routed
import DD.Scale.Classes
namespace DD.Scale
open KSum Physical Normalize Finset
noncomputable section

theorem series {r : ℕ → ℝ} (z : 0 ≤ r 0) (d : ∀ i, r (i+1) = 2*r i)
    {a : ℝ} (m : 0 ≤ a) (n : ℕ) :
    let u := ∑ i ∈ Finset.range n, if r i < a then r i else 0
    u ≤ 2*a ∧ u ≤ r n := by
  induction n with
  | zero => simp [z,m]
  | succ n h =>
    intro u
    unfold u
    rw [sum_range_succ,d]
    split
    · rename_i y
      constructor <;> linarith only [h.2,y]
    · rename_i y
      constructor <;> linarith only [h.1,y]

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Network V E}
   {F : Finset E} {c : E → ℝ} {T : Finset V} {f : V → V}
   {r : ℕ → ℝ} {d : ℝ}

def count (T : Finset V) (f : V → V) := (size T f:ℝ)-1

omit [DecidableEq E] in
theorem joined_count {X Y : Finset V} {a : ℝ} {x y : V} (z : 0 ≤ a)
    (m : x ∈ X) (n : y ∈ Y) (h : d ≤ a → f x=f y) :
    a*count (X ∪ Y) f ≤ a*count X f + a*count Y f + if a < d then a else 0 := by
  unfold count size
  rw [image_union]
  split
  · have v : (((X.image f) ∪ (Y.image f)).card:ℝ) ≤
        (X.image f).card+((Y.image f).card:ℝ) := by exact_mod_cast card_union_le _ _
    linarith only [mul_le_mul_of_nonneg_left v z]
  · rename_i nd
    have e : (X.image f ∩ Y.image f).Nonempty :=
      ⟨_,mem_inter.mpr ⟨mem_image_of_mem f m,by rw [h (le_of_not_gt nd)];exact mem_image_of_mem _ n⟩⟩
    have l : (1:ℕ) ≤ (X.image f ∩ Y.image f).card := card_pos.mpr e
    have v : (((X.image f) ∪ (Y.image f)).card:ℝ)+1 ≤
        (X.image f).card+((Y.image f).card:ℝ) := by
      exact_mod_cast (show (X.image f ∪ Y.image f).card + 1 ≤ _ from
        (Nat.add_le_add_left l _).trans_eq (card_union_add_card_inter _ _))
    linarith only [mul_le_mul_of_nonneg_left v z]

def toll (T : Finset V) (r : ℕ → ℝ) (id : ℕ → V → V) (n : ℕ) :=
  ∑ i ∈ Finset.range n, r i*count T (id i)

theorem routed_bound (p : ∀ i, 0 ≤ c i) (cover : spans G F T) (r0 : ∀ k, 0 ≤ r k)
    (twice : ∀ i, r (i+1) = 2*r i) (id : ℕ → V → V)
    (q : ∀ i, Level G c T F (r i) (id i))
    (t : BTree V) (hw : t.Nonneg) (lt : t.Routed (Route G (restricted c F)))
    (sub : t.labels.toFinset ⊆ T) (n : ℕ) :
    toll t.labels.toFinset r id n ≤ 2*(t.cost+t.nearMass-t.near) := by
  induction t with
  | tip x =>
    simp [toll,count,size,BTree.labels,BTree.cost,BTree.nearMass,BTree.near]
  | fork v i a j b ih jh =>
    obtain ⟨u,u0,y,v0⟩ := hw
    obtain ⟨l,via,s,x⟩ := lt
    have xy : (BTree.fork v i a j b).labels.toFinset =
        i.labels.toFinset ∪ j.labels.toFinset := by simp [BTree.labels]
    rw [xy,union_subset_iff] at sub
    let D := a+i.near+(b+j.near)
    have rep1 := List.mem_toFinset.mpr i.rep_mem
    have rep2 := List.mem_toFinset.mpr j.rep_mem
    have link : Close G c F i.rep j.rep D :=
      bounded_path p (cover _ (sub.1 rep1) _ (sub.2 rep2)) (joint (safe p F) l via s x)
    have bound (k : ℕ) : r k*count (i.labels.toFinset ∪ j.labels.toFinset) (id k) ≤
        r k*count i.labels.toFinset (id k) + r k*count j.labels.toFinset (id k) +
          if r k < D then r k else 0 :=
      joined_count (r0 k) rep1 rep2 (fun h => (q k).short _ (sub.1 rep1) _ (sub.2 rep2) (link.relax h))
    have z := sum_le_sum (s:=Finset.range n) (fun i _ => bound i)
    rw [sum_add_distrib,sum_add_distrib] at z
    have eq : (BTree.fork v i a j b).nearMass-(BTree.fork v i a j b).near =
        i.nearMass+j.nearMass := by rw [BTree.near,BTree.nearMass];ring
    rw [xy,BTree.cost]
    have a1 := ih u l sub.1
    have a2 := jh y s sub.2
    have a3 := (series (r0 0) twice (link.nn p) n).1
    unfold toll at a1 a2 ⊢
    dsimp only [D] at z a3
    linarith only [a1,a2,a3,z,eq]

theorem total_toll (p : ∀ i, 0 ≤ c i) (cover : spans G F T)
    (ne : T.Nonempty) (r0 : ∀ k, 0 ≤ r k)
    (twice : ∀ i, r (i+1) = 2*r i) (id : ℕ → V → V)
    (q : ∀ i, Level G c T F (r i) (id i)) (n : ℕ) :
    toll T r id n ≤ 4*bill c F := by
  obtain ⟨t,w,k,l,u⟩ := physical_tree p ne cover
  have h := routed_bound p cover r0 twice id q t w k l.subset n
  rw [l] at h
  have ht := t.near_nonneg w
  have far : t.near ≤ t.far := t.near_le_far
  linarith only [h,u,ht,far,t.mass_add_far_le_cost]
end
end DD.Scale
