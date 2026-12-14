import ST.State
/-! Giving each occurrence its own name. Only the leaf names must
subsequently go to distinct terminals. Internal sites may coincide. -/
namespace ST
open KSum Physical Normalize

namespace Branch
variable {Q : Type} [DecidableEq Q]

def Every (P : Q → Q → Prop) : Branch Q → Prop
  | .leaf _ => True
  | .node v _ l _ r _ => P v l.root ∧ P v r.root ∧ l.Every P ∧ r.Every P

omit [DecidableEq Q] in
theorem Similar.every {s t : Branch Q} (a : s.Similar t) {p : Q → Q → Prop} (h : s.Every p) :
    t.Every p := by
  induction a with
  | leaf => exact trivial
  | node f g x y =>
    rw [Every,←f.root_eq,←g.root_eq]
    exact ⟨h.1,h.2.1,x h.2.2.1,y h.2.2.2⟩
  | swap f g x y =>
    rw [Every,←f.root_eq,←g.root_eq]
    exact ⟨h.2.1,h.1,y h.2.2.2,x h.2.2.1⟩

theorem Built.edges {D : MapOn Q} {t : Branch Q} {up} {bend}
    (b : Built D t up bend) {p : Q → Q → Prop} (good : t.Every p) :
    ∀ i ∈ t.edges, p (D i).up i := by
  induction t generalizing up bend with
  | leaf => simp [Branch.edges]
  | node v m l a r d il ir =>
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · rw [names_eq] at hi
      rcases Finset.mem_insert.mp hi with e|k
      · rw [e,b.left.up]; exact good.1
      exact il b.left good.2.2.1 _ k
    rw [names_eq] at hi
    rcases Finset.mem_insert.mp hi with e|k
    · rw [e,b.right.up]; exact good.2.1
    exact ir b.right good.2.2.2 _ k
end Branch

namespace Problem

variable {V E Q : Type} [DecidableEq V] [DecidableEq Q] [DecidableEq E]
    {g : Problem V E} {x : Branch Q} {f f' : Q → V}

noncomputable def metric (g : Problem V E) (f : Q → V) (v w : Q) := (g.length (f v,f w):ℝ)
def openRow (g : Problem V E) (f : Q → V) (v w : Q) : Prop := g.available (f v,f w)

def Assigned (g : Problem V E) (f : Q → V) (x : Branch Q) :=
  x.Prices (g.metric f) ∧ x.Every (g.openRow f)

omit [DecidableEq E] in
theorem Assigned.congr (h : g.Assigned f x) (he : ∀ i∈x.names, f' i=f i) :
    g.Assigned f' x := by
  induction x with
  | leaf => exact ⟨trivial,trivial⟩
  | node v m l a r b il ir =>
    have L := fun i (k : i∈l.names) =>
      he i (Finset.mem_insert_of_mem (Finset.mem_union_left _ k))
    have R := fun i (k : i∈r.names) =>
      he i (Finset.mem_insert_of_mem (Finset.mem_union_right _ k))
    have left := il ⟨h.1.2.2.1,h.2.2.2.1⟩ L
    have right := ir ⟨h.1.2.2.2,h.2.2.2.2⟩ R
    have t := he v (Finset.mem_insert_self ..)
    refine ⟨⟨?_,?_,left.1,right.1⟩,?_,?_,left.2,right.2⟩
    · rw [metric,t,L _ l.root_in];exact h.1.1
    · rw [metric,t,R _ r.root_in];exact h.1.2.1
    · rw [openRow,t,L _ l.root_in];exact h.2.1
    rw [openRow,t,R _ r.root_in];exact h.2.2.1

def places : BTree V → ℕ
  | .tip _ => 1
  | .fork _ l _ r _ => places l + places r + 1

omit [DecidableEq V] in
theorem places_bound (t : BTree V) : places t + 1 ≤ 2^(t.height+1) := by
  induction t with
  | tip => simp [places,BTree.height]
  | fork _ l _ r _ il ir =>
    have a := il.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_right
      (le_max_left l.height r.height) 1))
    have b := ir.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_right
      (le_max_right l.height r.height) 1))
    rw [places,BTree.height,pow_succ _ (max l.height r.height+1)];omega

theorem allocate (good : g.Good) (t : BTree V)
    (pr : t.Routed (Route g.graph g.price)) (A : Finset Q) (size : places t ≤ A.card) :
    ∃ (x : Branch Q) (f : Q → V), x.Fresh ∧ x.names⊆A ∧
      f x.root = t.root ∧ x.leaves.image f = t.labels.toFinset ∧
      x.leaves.card = t.labels.length ∧ g.Assigned f x ∧ x.cost ≤ t.cost := by
  induction t generalizing A with
  | tip v =>
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<A.card from size)
    exact ⟨.leaf w,fun _ => v,trivial,Finset.singleton_subset_iff.mpr hw,rfl,
      by simp [Branch.leaves,BTree.labels],by simp [Branch.leaves,BTree.labels],⟨trivial,trivial⟩,
      le_rfl⟩
  | fork v l a r b il ir =>
    rw [places] at size
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<A.card by omega)
    have eq := Finset.card_erase_add_one hw
    obtain ⟨S,sub,cnt⟩ := Finset.exists_subset_card_eq (show places l ≤ (A.erase w).card by omega)
    let R := (A.erase w) \ S
    have rc : places r ≤ R.card := by
      rw [show R=_ by rfl,Finset.card_sdiff_of_subset sub];omega
    obtain ⟨L,f,gl,sl,fl,leavesL,cl,tl,al⟩ := il pr.1 S cnt.ge
    obtain ⟨H,h,gh,sh,fh,leavesH,ch,th,bh⟩ := ir pr.2.2.1 R rc
    have wl : w∉L.names := fun j => Finset.notMem_erase _ _ (sub (sl j))
    have wh : w∉H.names := fun j => Finset.notMem_erase _ _ (Finset.sdiff_subset (sh j))
    have sep : Disjoint L.names H.names :=
      Finset.disjoint_left.mpr fun _ l y => (Finset.mem_sdiff.mp (sh y)).2 (sl l)
    let out := fun i => if i=w then v else if i∈S then f i else h i
    have xl : ∀ i∈L.names, out i = f i := by
      intro i hi
      simp [out,sl hi,(Finset.mem_erase.mp (sub (sl hi))).1]
    have xh : ∀ i∈H.names, out i = h i := by
      intro i hi
      obtain ⟨k,n⟩ := Finset.mem_sdiff.mp (sh hi)
      simp [out,n,(Finset.mem_erase.mp k).1]
    have vr : out w = v := by simp [out]
    have Lr := (xl _ L.root_in).trans fl
    have Hr := (xh _ H.root_in).trans fh
    obtain ⟨ga,ya⟩ := good.distance pr.2.1
    obtain ⟨gb,yb⟩ := good.distance pr.2.2.2
    let x := Branch.node w .ordinary L (g.metric out w L.root) H (g.metric out w H.root)
    have fr : x.Fresh := ⟨gl,gh,wl,wh,sep⟩
    have l' := tl.congr xl
    have r' := th.congr xh
    refine ⟨x,out,fr,?_,vr,?_,?_,⟨⟨rfl,rfl,l'.1,r'.1⟩,?_,?_,l'.2,r'.2⟩,?_⟩
    · exact Finset.insert_subset hw ((Finset.union_subset
        (sl.trans sub) (sh.trans Finset.sdiff_subset)).trans (Finset.erase_subset ..))
    · rw [show x.leaves=L.leaves ∪ H.leaves by rfl,Finset.image_union,
        Finset.image_congr (show ∀i∈L.leaves,out i=f i from fun i h => xl i (L.leaves_sub h)),
        Finset.image_congr (show ∀i∈H.leaves,out i=h i from fun i j => xh i (H.leaves_sub j)),
        leavesL,leavesH,BTree.labels,List.toFinset_append]
    · rw [show x.leaves=L.leaves ∪ H.leaves by rfl,Finset.card_union_of_disjoint fr.sep,
        cl,ch,BTree.labels,List.length_append]
    · rw [openRow,vr,Lr];exact ga
    · rw [openRow,vr,Hr];exact gb
    unfold x
    rw [Branch.cost,BTree.cost,metric,metric,vr,Lr,Hr]
    linarith
end Problem
end ST
