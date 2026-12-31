import DD.Reduce.Cap
import DD.Orient
import DD.Group
namespace DD.Reduce
open KSum Finset Clock Twig
noncomputable section

variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V}
    {x : ι → ℝ} {A : Finset V} {R a b w : ℝ} {u v : V} {i j : BTree V}

/-- A cut taken in a descendant. The same charged function is carried to
the top. The folded tree keeps precisely the nearest distance, even
when an incoming stem is longer than the nearest leaf. -/
def Drop (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) (A : Finset V)
    (R : ℝ) (t : BTree V) (w : ℝ) : Prop :=
  ∃ (t' : BTree V) (w' : ℝ) (q : Finset V → ℝ),
    t'.Nonneg ∧ 0 ≤ w' ∧ t'.labels.Sublist t.labels ∧
    t'.labels.length < t.labels.length ∧
    w'+t'.near = w+t.near ∧ t'.cost+w' ≤ t.cost+w ∧ q ∅ = 0 ∧
    (∀ U, Discount R ((table R U t).edge w) ((table R U t').edge w') (q U)) ∧
    beta*(t'.cost+w') + value J G x q A ≤ beta*(t.cost+w)

theorem cut (hr : 0 ≤ R) (ha : 0 ≤ a) (hw : 0 ≤ w) (hb : 0 ≤ b) (hj : j.Nonneg)
    (large : (BTree.fork v (.tip u) a j b).cost + w < R)
    (first : a ≤ b+j.near)
    (price : value J G x (due R j b u a) A ≤ beta*(j.cost+b)) :
    Drop J G x A R (.fork v (.tip u) a j b) w := by
  have le : a+w < R := by
    rw [BTree.cost,BTree.cost] at large
    linarith [cost_nonneg hj]
  refine ⟨.tip u,a+w,due R j b u a,trivial,add_nonneg ha hw,?_,?_,?_,?_,
    due_empty u hr hj hb ha,?_,?_⟩
  · rw [BTree.labels];exact List.sublist_append_left ..
  · simp only [BTree.labels,List.length_append]
    have nn := List.length_pos_of_mem j.rep_mem
    omega
  · rw [BTree.near,BTree.near,BTree.near,add_zero,add_zero,min_eq_left first,add_comm]
  · simp only [BTree.cost];linarith [cost_nonneg hj]
  · intro U
    rw [table];exact split U u ha hw le ((lawful hr hj).edge hb)
  · simp only [BTree.cost];linarith only [price]

theorem upL (h : Drop J G x A R i a) (hr : 0 ≤ R)
    (hj : j.Nonneg) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    Drop J G x A R (.fork v i a j b) w := by
  obtain ⟨t,d,q,ht,hd,sub,sm,eq,cost,e,less,bound⟩ := h
  refine ⟨.fork v t d j b,w,q,⟨ht,hd,hj,hb⟩,hw,?_,?_,?_,?_,e,?_,?_⟩
  · exact sub.append_right _
  · simp only [BTree.labels,List.length_append]
    omega
  · simp only [BTree.near,eq]
  · simp only [BTree.cost];linarith only [cost]
  · intro U
    rw [table,table]
    exact ((less U).join ((lawful hr hj).edge hb)).edge hw
  · simp only [BTree.cost];linarith only [bound]

theorem upR (h : Drop J G x A R j b) (hr : 0 ≤ R)
    (hi : i.Nonneg) (ha : 0 ≤ a) (hw : 0 ≤ w) :
    Drop J G x A R (.fork v i a j b) w := by
  obtain ⟨t,d,q,ht,hd,sub,sm,eq,cost,e,less,bound⟩ := h
  refine ⟨.fork v i a t d,w,q,⟨hi,ha,ht,hd⟩,hw,?_,?_,?_,?_,e,?_,?_⟩
  · exact sub.append_left _
  · simp only [BTree.labels,List.length_append];omega
  · simp only [BTree.near,eq]
  · simp only [BTree.cost];linarith only [cost]
  · intro U
    rw [table,table]
    exact ((less U).join' ((lawful hr hi).edge ha)).edge hw
  · simp only [BTree.cost];linarith only [bound]

def Local (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ)
    (i : BTree V) (a : ℝ) (j : BTree V) (b : ℝ) : Prop :=
  match i,j with
  | .tip u,.tip v => 69/50 < mu J G x {u,v}
  | .tip _,.fork .. => 3*(b+j.near) ≤ 10*a
  | .fork ..,_ => True

def Normal (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) : BTree V → Prop
  | .tip _ => True
  | .fork _ i a j b => Normal J G x i ∧ Normal J G x j ∧ Local J G x i a j b
end
end DD.Reduce
