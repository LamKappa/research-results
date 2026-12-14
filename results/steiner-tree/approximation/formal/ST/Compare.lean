import ST.Naming
/-! Every rooted comparison of sufficiently small height has one
complete, internally feasible entry in the physical menu. -/
namespace ST
open KSum Physical Normalize

theorem edge_floor {I V : Type} [DecidableEq I] {G : Network V I} {S : Finset I}
    {T : Finset V} (nt : T.Nonempty) (en : internal G S T) (sp : spans G S T) :
    T.card-1 ≤ S.card := by
  obtain ⟨X,h,_,size⟩ := forest_trim_rank G en (le_refl 1) (Finset.card_pos.mpr nt)
    ((quota_one nt).mpr sp)
  exact size.ge.trans (Finset.card_le_card h)

namespace Problem
variable {Q V E : Type} [DecidableEq Q] [DecidableEq V] [DecidableEq E]
    {g : Problem V E} {t : Item Q} {f : Q → V}

theorem internal_map (ok : t.OK) (f : Q → V) :
    internal (pairs V) (links t f) (vertices t f) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  have a := ok.internal i hi
  exact ⟨Finset.mem_image_of_mem _ a.1,Finset.mem_image_of_mem _ a.2⟩

theorem connected_map (sp : spans t.current.net t.current.used t.ports) (f : Q → V) :
    spans (pairs V) (links t f) (vertices t f) := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  exact route_map f (fun k hk => step (G:=pairs V)
    (Finset.mem_image_of_mem (link t f) hk)) (sp _ hi _ hj)

variable [Fintype Q] [Fintype V]

theorem cover (good : g.Good) (N : ℕ) (capacity : 2^(N+1) ≤ Fintype.card Q)
    (b : BTree V) (pr : b.Routed (Route g.graph g.price)) (h : b.height ≤ N)
    (nd : b.labels.Nodup) (sub : b.labels.toFinset ⊆ g.terms) (many : 2 ≤ b.labels.toFinset.card) :
    ∃ a ∈ g.menu Q, inside a.1 b.labels.toFinset ∧ spans (pairs V) a.1 b.labels.toFinset ∧
      a.1.card=b.labels.toFinset.card-1 ∧ (a.2.2.1:ℝ) ≤ baseRate*b.cost ∧
      a.1.card ≤ Fintype.card Q := by
  have enough : places b ≤ (Finset.univ : Finset Q).card := by
    rw [Finset.card_univ]
    exact (Nat.le_succ _).trans ((places_bound b).trans
      ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ h)).trans capacity))
  obtain ⟨x,f,fresh,_,_,image,count,assigned,low⟩ :=
    allocate good b pr (Finset.univ : Finset Q) enough
  have nn : ∀ i j, 0 ≤ g.metric f i j := fun _ _ => Rat.cast_nonneg.mpr (good.len_nn _)
  obtain ⟨t,ok,port,sp,n,eq,v,D,e,z,r,s⟩ :=
    Branch.seed fresh assigned.1 (assigned.1.pos nn)
  have mapped : vertices t f = b.labels.toFinset := by rw [vertices,port,image]
  have count' : t.current.used.card = b.labels.toFinset.card-1 := by
    rw [List.toFinset_card_of_nodup nd,←count,←port,←n,Nat.add_sub_cancel]
  have en := internal_map ok f
  have tree := connected_map sp f
  rw [mapped] at en tree
  have size : (links t f).card = t.current.used.card := by
    apply Finset.card_image_le.antisymm
    rw [count']
    exact edge_floor (Finset.card_pos.mp (by omega)) en tree
  have att : g.Attached t f := by
    refine ⟨ok,mapped.symm ▸ sub,size,?_⟩
    intro i hi
    rw [s] at hi
    rw [row,r]
    exact z.edges (e.every assigned.2) i hi
  have exactPay : (t.rating (g.costs t f):ℝ) ≤ baseRate*b.cost := by
    rw [Item.rating_cast]
    exact eq.trans (mul_le_mul_of_nonneg_left low baseRate_pos.le)
  exact ⟨_,att.offered,en,tree,size.trans count',exactPay,size.le.trans
    (Finset.card_le_univ t.current.used)⟩
end Problem
end ST
