import DD.Reduce.Trim
import DD.Reduce.Leaf

/-! Absorb both reductions of §1.2 at any depth. A comparison over
unmarked sets uses a fixed original leaf population, including the optional
outside fee label. No independence of the outside label is needed. -/
namespace DD.Reduce
open KSum Finset Clock Twig
variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V}
    {x : ι → ℝ} {A : Finset V} {R a b w : ℝ} {u v : V} {i j t : BTree V}

def Account (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) (A : Finset V)
    (R : ℝ) (t : BTree V) (w : ℝ) (v : V) (b : ℝ) : Prop :=
  value J G x (due R t w v b) A ≤ beta*(t.cost+w)

def Through (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) (A : Finset V)
    (R : ℝ) (n : ℕ) : Prop :=
  ∀ t : BTree V, t.labels.length ≤ n → t.labels.Nodup → labels t ⊆ A → t.Nonneg →
    ∀ w, 0 ≤ w → ∀ v ∈ A, ∀ b, 0 ≤ b → 10*b ≤ 3*(w+t.near) →
      t.cost+w+b < R → Account J G x A R t w v b

def Reduced : Prop :=
  ∀ {V ι : Type} [DecidableEq V] (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ)
    (A : Finset V) (R : ℝ), Rates J G x A →
    ∀ t : BTree V, t.labels.Nodup → labels t ⊆ A → t.Nonneg → Sorted t →
      Normal J G x t → Inner t →
      ∀ w, 0 ≤ w → ∀ v ∈ A, ∀ b, 0 ≤ b → 10*b ≤ 3*(w+t.near) →
        t.cost+w+b < R → Account J G x A R t w v b

variable {n : ℕ}

theorem shorten (rates : Rates J G x A) (ih : Through J G x A R n)
    (sd : Sorted t) (nd : t.labels.Nodup) (nt : t.Nonneg) (inc : labels t ⊆ A)
    (hw : 0 ≤ w) (size : t.cost+w < R) (count : t.labels.length ≤ n+1) :
    Normal J G x t ∨ Drop J G x A R t w := by
  induction t generalizing w with
  | tip u => exact .inl trivial
  | fork v i a j b il ir =>
    have hr := (add_nonneg (cost_nonneg nt) hw).trans_lt size
    obtain ⟨si,sj,ord⟩ := sd
    obtain ⟨hi,ha,hj,hb⟩ := nt
    rw [BTree.labels,List.nodup_append] at nd
    rw [labels_fork,union_subset_iff] at inc
    rw [BTree.labels,List.length_append] at count
    have sm : i.cost + a + j.cost + b + w < R := size
    have sa : i.cost + a < R := by linarith [cost_nonneg hj]
    have sb : j.cost + b < R := by linarith [cost_nonneg hi]
    rcases il si nd.1 hi inc.1 ha sa (by omega) with li|l
    · rcases ir sj nd.2.1 hj inc.2 hb sb (by omega) with lj|r
      · by_cases good : Local J G x i a j b
        · exact .inl ⟨li,lj,good⟩
        right
        cases i with
        | fork => exact (good trivial).elim
        | tip u =>
          have hu : u ∈ A := inc.1 (by simp)
          have le := ord.1
          rw [BTree.near,add_zero] at le
          apply cut hr.le ha hw hb hj size le
          cases j with
          | tip z =>
            have hz : z ∈ A := inc.2 (by simp)
            rw [BTree.near,add_zero] at le
            rw [BTree.cost,zero_add]
            exact leaf_drop rates hz hu hr.le hb ha le (le_of_not_gt good)
          | fork z l c r d =>
            have limit : 3*(b+(BTree.fork z l c r d).near) ≤ 10*a → False := good
            have hlt : 10*a ≤ 3*(b+(BTree.fork z l c r d).near) := (lt_of_not_ge limit).le
            have short : (BTree.fork z l c r d).labels.length ≤ n := by
              rw [BTree.labels,List.length_singleton] at count
              omega
            exact ih _ short nd.2.1 inc.2 hj b hb u hu a ha hlt
              (by rw [BTree.cost] at sm;linarith)
      · exact Or.inr (upR r hr.le hi ha hw)
    · exact Or.inr (upL l hr.le hj hb hw)

theorem consume (rates : Rates J G x A) (ih : Through J G x A R n)
    (e : Drop J G x A R t w) (count : t.labels.length ≤ n+1)
    (nd : t.labels.Nodup) (nt : t.Nonneg) (inc : labels t ⊆ A)
    (hw : 0 ≤ w) (hv : v ∈ A) (hb : 0 ≤ b) (small : 10*b ≤ 3*(w+t.near))
    (size : t.cost+w+b < R) : Account J G x A R t w v b := by
  obtain ⟨u,z,q,hu,hz,sub,l,eq,le,zero,absorb,pay⟩ := e
  have hr := (add_nonneg (add_nonneg (cost_nonneg nt) hw) hb).trans size.le
  have iu : labels u ⊆ A := fun _ m => inc (List.mem_toFinset.mpr
    (sub.subset (List.mem_toFinset.mp m)))
  have sn : u.cost+z+b < R := by linarith
  have paid := ih u (by omega) (nd.sublist sub) iu hu z hz v hv b hb (by rwa [eq]) sn
  unfold Account at paid ⊢
  have cmp : value J G x (due R t w v b) A ≤
      value J G x (fun U => due R u z v b U + q U) A := by
    refine univ_mono rates.toCover ?_ (due_empty _ hr nt hw hb) ?_
    · intro s _
      exact (absorb s).final (charge_pos s v hb) ((due_le s v u R z hb).trans_lt sn)
    · rw [zero,add_zero,due_empty _ hr hu hz hb]
  rw [value_add] at cmp
  linarith only [paid,cmp,pay]

theorem marker (t : BTree V) (n : t.Nonneg) :
    table 0 ∅ t = ⟨0,0,t.near⟩ := by
  induction t with
  | tip v => simp [table,BTree.near]
  | fork v i a j b l r =>
    obtain ⟨ni,na,nj,nb⟩ := n
    have z : 0 ≤ min (a+i.near) (b+j.near) :=
      le_min (add_nonneg na (i.near_nonneg ni)) (add_nonneg nb (j.near_nonneg nj))
    simp only [table,l ni,r nj,Port.edge,Port.join,zero_add,add_zero,min_eq_left na,
      min_eq_left nb,min_eq_left z,BTree.near,add_comm i.near,add_comm j.near]

theorem through (normal : Reduced) (rates : Rates J G x A) (R : ℝ) (n : ℕ) :
    Through J G x A R n := by
  induction n with
  | zero =>
    intro t e
    have := List.length_pos_of_mem t.rep_mem
    omega
  | succ n ih =>
    intro t count nd inc nt w hw v hv b hb near sz
    cases t with
    | tip u =>
      have m : u ∈ A := inc (by simp)
      rw [BTree.near,add_zero] at near
      rw [BTree.cost,zero_add] at sz
      rw [Account,BTree.cost,zero_add]
      exact leaf_small rates m hv (by linarith) hw hb near
    | fork a i u j y =>
      let T := BTree.fork a i u j y
      obtain ⟨s,hs,ns,perm,cs,tableEq⟩ := Twig.sort T nt
      have lu : labels s ⊆ A := fun _ m => inc (List.mem_toFinset.mpr
        (perm.mem_iff.mp (List.mem_toFinset.mp m)))
      have nd' := perm.symm.nodup nd
      have cnt : s.labels.length ≤ n+1 := perm.length_eq.le.trans count
      have eq : s.near = T.near := by
        have e := tableEq 0 ∅
        rw [marker s ns,marker _ nt] at e
        exact congrArg Port.s e
      have near' : 10*b ≤ 3*(w+s.near) := by rw [eq];exact near
      have size : s.cost+w+b < R := by rw [cs];exact sz
      have proof : Account J G x A R s w v b := by
        rcases shorten rates ih hs nd' ns lu hw (by linarith) cnt with ok|drop
        · have ii : Inner s := by
            cases s with
            | tip e =>
              have ee := perm.length_eq
              simp only [T,BTree.labels,List.length_append,List.length_singleton] at ee
              have l := List.length_pos_of_mem i.rep_mem
              have r := List.length_pos_of_mem j.rep_mem
              omega
            | fork => trivial
          exact normal J G x A R rates s nd' lu ns hs ok ii w hw v hv b hb near' size
        · exact consume rates ih drop cnt nd' ns lu hw hv hb near' size
      have e : due R s w v b = due R T w v b := by funext U; rw [due,due,tableEq]
      rw [Account,e,cs] at proof
      exact proof

theorem comparison (normal : Reduced) : Twig.Comparison := by
  intro V ι _ J G x t w R nd ht hw size h
  have mem : t.rep ∈ labels t := List.mem_toFinset.mpr t.rep_mem
  have p := through normal h R t.labels.length t le_rfl nd (Subset.refl _) ht w hw
    t.rep mem 0 le_rfl (by linarith [t.near_nonneg ht]) (by simpa using size)
  have e : due R t w t.rep 0 = price R t w := by
    funext U
    have zero : 0 ≤ R := (add_nonneg (cost_nonneg ht) hw).trans size.le
    have eq : fee U t.rep 0 = 0 := by simp [fee]
    rw [due,eq,out_open ((lawful zero ht).edge hw)]
    rfl
  rw [Account,e] at p
  exact p
end DD.Reduce
