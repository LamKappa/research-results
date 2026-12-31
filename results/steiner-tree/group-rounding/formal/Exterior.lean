import DD.Minimum
/-!
The outside-leaf statement of §1.2. This supplement imports the
unmodified base snapshot. It does not change or support the derivation
of the main theorem, which only required the internal recursion.
-/

/-!
Supplement to the D §1.2 alignment check. No extra group constraint
is imposed on a set containing the new external label. We use the
original clocks, even for the single outside variable.
-/
namespace DD.Outside
open KSum Clock Price Early Budget Twig Reduce Finset Weave
noncomputable section
variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V}
    {x : ι → ℝ} {A : World V ι} {B H : Finset V} {R a b w : ℝ} {u v : V} {t : BTree V}

theorem project (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) (l : ℝ)
    (B H : Finset V) (f : Finset V → ℝ) :
    avg J G x l B (fun S => f (S ∩ H)) = avg J G x l (B ∩ H) f := by
  classical
  induction J using Finset.induction_on generalizing B with
  | empty => simp
  | @insert i J hi ih =>
    have e : (B \ G i) ∩ H = (B ∩ H) \ G i := by
      ext y
      simp only [mem_inter,mem_sdiff]
      tauto
    rw [avg_insert hi,avg_insert hi,ih,ih,e]

def mean (A : World V ι) (v : V) (l : ℝ) : (Finset V → ℝ) →ₗ[ℝ] ℝ where
  toFun := avg A.J A.G A.x l (insert v A.U)
  map_add' := fun _ _ => avg_add
  map_smul' := fun r _ => avg_scale r

theorem marginal (A : World V ι) (v : V) (l : ℝ) (f : Finset V → ℝ) :
    mean A v l (fun S => f (S ∩ A.U)) = A.mean l f := by
  change avg _ _ _ _ _ _ = _
  rw [project,inter_eq_right.mpr (subset_insert ..)]
  rfl

theorem extended (A : World V ι) (hv : A.μ {v} = 1) :
    Cover A.J A.G A.x (insert v A.U) := by
  refine ⟨A.rates.nonneg,?_⟩
  intro i mem
  rcases mem_insert.mp mem with rfl|k
  · exact hv
  exact A.rates.full i k

theorem depend (m : labels t ⊆ H) (S : Finset V) :
    Twig.table R (S ∩ H) t = Twig.table R S t ∧
    ∀ w, quote (S ∩ H) t w = quote S t w := by
  induction t with
  | tip x =>
    have hx : x ∈ H := m (by simp)
    simp [Twig.table,quote,hx]
  | fork z i a j b ih jh =>
    rw [labels_fork,union_subset_iff] at m
    have ii : i.rep ∈ H := m.1 (List.mem_toFinset.mpr i.rep_mem)
    have jj : j.rep ∈ H := m.2 (List.mem_toFinset.mpr j.rep_mem)
    obtain ⟨it,iq⟩ := ih m.1
    obtain ⟨jt,jq⟩ := jh m.2
    simp [Twig.table,it,jt,quote,iq,jq,ii,jj]

theorem outside_le (A : World V ι) (v : V) (l : ℝ) {f g : Finset V → ℝ}
    (hl : 0 ≤ l) (le : ∀ S, f S ≤ g (S ∩ A.U)) :
    mean A v l f ≤ A.mean l g := by
  rw [←marginal A v l g]
  exact avg_mono A.rates.nonneg hl (fun S _ => le S)

theorem cut_value (A : World V ι) (hv : A.μ {v} = 1) {f : Finset V → ℝ} (z : f ∅ = 0) :
    value A.J A.G A.x (fun S => f (S ∩ A.U)) (insert v A.U) = value A.J A.G A.x f A.U := by
  have z' : (fun S => f (S ∩ A.U)) (∅:Finset V) = 0 := by simp [z]
  have h := integration (q := fun S => f (S ∩ A.U)) (extended A hv) (Subset.refl _) z'
  have g := integration A.rates.toCover (Subset.refl _) z
  exact le_antisymm (h.le g fun l _ => (marginal A v l f).le)
      (g.le h fun l _ => (marginal A v l f).ge)

theorem last (A : World V ι) (hv : A.μ {v} = 1)
    (inc : labels t ⊆ A.U) (hb : 0 ≤ b) (z : due R t w v b ∅ = 0) :
    future A.J A.G A.x (due R t w v b) (insert v A.U) Price.cut ≤
        A.last (due R t w v b) := by
  rw [A.night_pay z]
  refine (evaluate (extended A hv) (Subset.refl _) z Price.cut).le
    (evaluate A.rates.toCover (Subset.refl _) z Price.cut) ?_
  intro l hl
  refine outside_le A v l (cut_pos.le.trans hl) ?_
  intro S
  rw [due,due,(depend inc S).1]
  refine min_le_min le_rfl (add_le_add le_rfl ?_)
  unfold fee
  by_cases q : v ∈ S <;> by_cases s : v ∈ A.U <;> simp [q,s,hb]
end
end DD.Outside

/- The early outside charge needs only the two singleton marginals
and association under the same group clocks, not a mixed LP row. -/
namespace DD.Outside
open KSum Clock Price Early Budget Twig Reduce Finset Weave
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {R b w : ℝ} {v : V} {t : BTree V}

def day (A : World V ι) (v : V) : (Finset V → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun f => Budget.early (fun l => mean A v l f)
  map_add' := fun _ _ => by simp only [map_add,Lin.add]
  map_smul' := fun r _ => by simp only [map_smul,RingHom.id_apply,smul_eq_mul,Lin.mul]

theorem smooth (A : World V ι) (v : V) (f : Finset V → ℝ) :
    Continuous (fun l => mean A v l f) := by
  change Continuous (fun l => avg A.J A.G A.x l (insert v A.U) f)
  unfold avg
  fun_prop

theorem daily (A : World V ι) (v : V) {f g : Finset V → ℝ}
    (le : ∀ S, f (S ∩ A.U) ≤ g S) : A.first f ≤ day A v g := by
  apply Budget.compare (fixed_cont ..) (smooth ..)
  intro l h
  rw [←marginal A v l f]
  exact avg_mono A.rates.nonneg h.1.le (fun S _ => le S)

theorem clipped_price (h : A.Region t) (v : V) (w : ℝ) :
    day A v (fun S => (quote S t w).paid) =
      A.first (fun S => (quote S t w).paid) := by
  apply congrArg Budget.early
  funext l
  refine Eq.trans ?_ (marginal A v l (fun S => (quote S t w).paid))
  apply congrArg (mean A v l)
  funext S
  rw [(depend (R:=0) h.sub S).2 w]

theorem unit_upper (h : A.Region t) (hv : A.μ {v} = 1) (hw : 0 ≤ w) (b : ℝ)
    {l : ℝ} (hl : 0 ≤ l) :
    mean A v l (closeCost t w v b) ≤
      density 0 1 l*b + q l^2*wsum A t w l - density 0 2 l*max 0 (slack t w-b) := by
  let F (S : Finset V) := b-min b (Y t w S)
  let C := clear {v,t.rep}
  have z : Antitone F := fun _ _ le => sub_le_sub_left (min_le_min le_rfl (raw_mono t w le)) _
  have v1 : mean A v l C * mean A v l F ≤ mean A v l (fun S => C S * F S) :=
    associated_down A.rates.nonneg hl (clear_anti {v,t.rep}) z
  have hcov := extended A hv
  have mv : v ∈ insert v A.U := mem_insert_self ..
  have mr : t.rep ∈ insert v A.U := mem_insert_of_mem h.rep
  have c : q l^2 ≤ mean A v l C := by
    have pr := Four.pair_clear hcov mv mr l
    exact (le_add_of_nonneg_right (excess_nn hcov hl mv mr)).trans_eq pr.symm
  have same : mean A v l F = A.mean l F := by
    refine Eq.trans ?_ (marginal A v l F)
    apply congrArg (mean A v l)
    funext S
    dsimp only [F,Y]
    rw [(depend (R:=0) h.sub S).2 w]
  have lower := A.nn hl (f:=F) (fun _ _ => sub_nonneg.mpr (min_le_left ..))
  have m := (mul_le_mul_of_nonneg_right c (show 0 ≤ mean A v l F by rw [same];exact lower)).trans v1
  have ident : A.mean l F = b-wsum A t w l + A.mean l (fun S => max 0 (Y t w S-b)) := by
    have g : F = (fun S => b-Y t w S + max 0 (Y t w S-b)) := by
      funext S;rw [Site.slack_diff];dsimp [F];ring
    rw [g,Lin.add,Lin.sub,A.const];rfl
  rw [same,ident] at m
  have j := mul_le_mul_of_nonneg_left (saving_at h hw b hl) (sq_nonneg (q l))
  have a : mean A v l (missed v) = p l := mean_miss hcov mv l
  have base : mean A v l (fun _ => 1) = 1 := avg_const _
  unfold closeCost
  rw [Lin.sub,Lin.mul,Lin.sub,base,a]
  dsimp only [C,F] at m
  dsimp only [density]
  norm_num only
  unfold q at m j ⊢
  linarith only [m,j]

theorem outside_price (h : A.Region t) (hv : A.μ {v} = 1) (hw : 0 ≤ w) (b : ℝ) :
    day A v (closeCost t w v b) ≤ Budget.early (psi A t w) + outside t w b := by
  let f := fun l => density 0 1 l*b+q l^2*wsum A t w l-density 0 2 l*max 0 (slack t w-b)
  have u : day A v (closeCost t w v b) ≤ Budget.early f :=
    Budget.compare (smooth ..) (by dsimp only [f,wsum];fun_prop)
      (fun _ r => unit_upper h hv hw b r.1.le)
  refine u.trans_eq ?_
  have eq : f = fun l => psi A t w l + (density 0 1 l*b - density 0 3 l*(w+t.near) +
      density 1 2 l*slack t w - density 0 2 l*max 0 (slack t w-b)) := by
    funext l;dsimp only [f,psi,density];ring
  rw [eq,Lin.add]
  simp only [Lin.add,Lin.times,Lin.sub,book1,book2,book3,book4]
  rw [outside];ring

theorem first (h : A.Region t) (hv : A.μ {v} = 1) (hw : 0 ≤ w) (R b : ℝ) :
    day A v (due R t w v b) ≤ charged A t w + outside t w b -
      day A v (relief R t w v b) := by
  unfold relief
  rw [Lin.sub,Lin.add,charged,clipped_price h]
  linarith only [outside_price h hv hw b]

end
end DD.Outside

/- Transfer the savings for every real mask before taking expectations.
Only the internal part of the mask is used to choose an improvement.
The closing price still uses the true value of the outside indicator. -/
namespace DD.Outside
open KSum Clock Price Early Budget Twig Reduce Finset Weave Block
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {R b w : ℝ} {v : V} {t : BTree V} {f : Finset V → ℝ}

theorem savings (h : A.Region t) (g : Branch.Gain ⟨t,w⟩ R f) (v : V) (b : ℝ) :
    A.first f ≤ day A v (relief R t w v b) := by
  apply daily
  intro S
  apply Block.rescue
  have j := g (S ∩ A.U)
  simp only [Branch.Solid,Branch.port,Branch.charge,Branch.carry,Branch.v] at j ⊢
  rw [(depend (R:=R) h.sub S).1,(depend (R:=R) h.sub S).2 w] at j
  simpa only [mem_inter,h.rep,and_true] using j

theorem enough (m : A.Region t) (inn : Inner t) (w0 : 0 ≤ w)
    (limit : 10*b ≤ 3*(w+t.near)) (v : V) (p : ℝ) (d : InBand p) :
    marginCost t w + outside t w b + b*mass A t p ≤
      decideAt A (Weave.table A) p t w b + day A v (relief R t w v b) := by
  have entry := plain_tree nominal_bound d R t m w b w0 zero (zero_ok ..)
  obtain ⟨k,f,c,s,_,e,u⟩ := entry
  have kk := e rfl
  subst k
  obtain ⟨g,rfl⟩ := s.tail
  have r := savings m g v b
  have cost := root_base m inn d w0 limit
  have extra := surcharge m inn w0
  change 0 ≤ decideAt A (Weave.table A) p t w b - allowance A p t w b zero -
    penny*(t.cost+w)+A.first f + pending ⟨t,w⟩ 0 at u
  unfold marginCost
  rw [penny] at u
  linarith only [u,r,cost,extra]

theorem normalized (h : A.Region t) (inn : Inner t)
    (hv : A.μ {v} = 1) (hw : 0 ≤ w) (hb : 0 ≤ b)
    (limit : 10*b ≤ 3*(w+t.near)) (sz : t.cost+w+b < R) :
    Account A.J A.G A.x (insert v A.U) R t w v b := by
  obtain ⟨W⟩ := blend A
  have m := W.le _ _ (enough (R:=R) h inn hw limit v)
  rw [Lin.add,W.fixed,Lin.mul,W.mass_eq h,Lin.add,W.fixed] at m
  have size : t.cost ≤ R := by linarith
  have z : due R t w v b ∅ = 0 := due_empty v ((cost_nonneg h.legal).trans size) h.legal hw hb
  have value0 : day A v (due R t w v b) =
      value A.J A.G A.x (due R t w v b) (insert v A.U) -
        future A.J A.G A.x (due R t w v b) (insert v A.U) Price.cut :=
    early_price (split_time (extended A hv) (Subset.refl _) z Price.cut)
  have f := control W (all_funded A R) h hw size b
  rw [leaves] at f
  have k := (last A hv h.sub hb z).trans (Late.final_bill h size hw hb v)
  unfold marginCost at m
  rw [Account,beta]
  linarith only [m,k,f,value0,first h hv hw R b,dropRet h hw]

end
end DD.Outside

/-! Keep the full population for the outside fee, but use only
the internal population for a reduction inside the given tree. -/
namespace DD.Outside
open KSum Clock Price Early Budget Twig Reduce Finset
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {R b w : ℝ} {u v : V} {t : BTree V} {n : ℕ}

theorem single {J : Finset ι} {G : ι → Finset V} {x : ι → ℝ} {B : Finset V}
    (h : Cover J G x B) (hu : u ∈ B) (hv : v ∈ B)
    (hr : 0 ≤ R) (hw : 0 ≤ w) (hb : 0 ≤ b) :
    value J G x (due R (.tip u) w v b) B ≤ w + b/2 := by
  have exact_price : value J G x (token u v w b) B =
      w + b*(1-1/mu J G x {u,v}) := by
    unfold token
    rw [value_add,value_scale,value_scale,value_sub,value_single h hu,
      value_pair h hu hv,mul_one]
  have pair := pair_bounds h hu hv
  have discount : 1-1/mu J G x {u,v} ≤ 1/2 := by
    rw [mu_pair h hu hv]
    have l : 0 < 2-sigma J G x {u,v} := by linarith [pair.2]
    have e : 1/2 ≤ 1/(2-sigma J G x {u,v}) := by rw [le_div_iff₀ l];linarith [pair.1]
    linarith
  have pay : value J G x (token u v w b) B ≤ w+b/2 :=
    by linarith only [exact_price,mul_le_mul_of_nonneg_left discount hb]
  refine le_trans ?_ pay
  refine univ_mono h ?_ (due_empty v hr trivial hw hb) (by simp [token,missed])
  intro Y _
  by_cases m : u ∈ Y
  · apply (min_le_right ..).trans
    change ask R Y (.tip u) w + fee Y v b ≤ _
    have z := ask_le R Y (.tip u) w
    rw [BTree.cost,zero_add] at z
    by_cases q : v ∈ Y <;> simpa [fee,token,missed,m,q] using
      (show ask R Y (.tip u) w ≤ w from z)
  · apply (min_le_left ..).trans
    simp [Twig.table,m,Port.edge,token,missed]

def Across (A : World V ι) (v : V) (R : ℝ) (n : ℕ) : Prop :=
  ∀ t : BTree V, t.labels.length ≤ n → t.labels.Nodup → labels t ⊆ A.U → t.Nonneg →
    ∀ w, 0 ≤ w → ∀ b, 0 ≤ b → 10*b ≤ 3*(w+t.near) →
      t.cost+w+b < R → Account A.J A.G A.x (insert v A.U) R t w v b

theorem pay_drop (hv : A.μ {v} = 1) (ih : Across A v R n)
    (e : Drop A.J A.G A.x A.U R t w) (count : t.labels.length ≤ n+1)
    (nd : t.labels.Nodup) (nt : t.Nonneg) (inc : labels t ⊆ A.U)
    (hw : 0 ≤ w) (hb : 0 ≤ b) (small : 10*b ≤ 3*(w+t.near)) (size : t.cost+w+b < R) :
    Account A.J A.G A.x (insert v A.U) R t w v b := by
  obtain ⟨u,z,q,hu,hz,sub,l,eq,le,zq,absorb,pay⟩ := e
  have hr := (add_nonneg (add_nonneg (cost_nonneg nt) hw) hb).trans size.le
  have iu : labels u ⊆ A.U := fun _ m => inc (List.mem_toFinset.mpr
    (sub.subset (List.mem_toFinset.mp m)))
  have sn : u.cost+z+b < R := by linarith
  have paid := ih u (by omega) (nd.sublist sub) iu hu z hz b hb (by rwa [eq]) sn
  unfold Account at paid ⊢
  have cmp : value A.J A.G A.x (due R t w v b) (insert v A.U) ≤
      value A.J A.G A.x (fun S => due R u z v b S + q (S ∩ A.U)) (insert v A.U) := by
    refine univ_mono (extended A hv) ?_ (due_empty _ hr nt hw hb) ?_
    · intro S _
      have step := absorb (S ∩ A.U)
      rw [(depend inc S).1,(depend iu S).1] at step
      exact step.final (charge_pos S v hb) ((due_le S v u R z hb).trans_lt sn)
    · simp only [empty_inter,zq,add_zero,due_empty _ hr hu hz hb]
  rw [value_add,cut_value A hv zq] at cmp
  linarith only [cmp,paid,pay]

theorem across (A : World V ι) (v : V) (hv : A.μ {v} = 1) (R : ℝ) (n : ℕ) :
    Across A v R n := by
  induction n with
  | zero =>
    intro t h
    have := List.length_pos_of_mem t.rep_mem
    omega
  | succ n ih =>
    intro t count nd inc nt w hw b hb near sz
    cases t with
    | tip u =>
      have m : u ∈ A.U := inc (by simp)
      rw [BTree.near,add_zero] at near
      rw [BTree.cost,zero_add] at sz
      rw [Account,BTree.cost,zero_add]
      refine (single (extended A hv) (mem_insert_of_mem m) (mem_insert_self ..)
        (by linarith) hw hb).trans ?_
      unfold beta
      linarith
    | fork a i u j y =>
      let T := BTree.fork a i u j y
      obtain ⟨s,hs,ns,perm,cs,tableEq⟩ := Twig.sort T nt
      have lu : labels s ⊆ A.U := fun _ m => inc (List.mem_toFinset.mpr
        (perm.mem_iff.mp (List.mem_toFinset.mp m)))
      have nd' := perm.symm.nodup nd
      have cnt : s.labels.length ≤ n+1 := perm.length_eq.le.trans count
      have eq : s.near = T.near := by
        have e := tableEq 0 ∅
        rw [marker s ns,marker _ nt] at e
        exact congrArg Port.s e
      have near' : 10*b ≤ 3*(w+s.near) := by rw [eq];exact near
      have size : s.cost+w+b < R := by rw [cs];exact sz
      have proof : Account A.J A.G A.x (insert v A.U) R s w v b := by
        have old := through (Weave.reduced (Block.target nominal_bound)) A.rates R n
        rcases shorten A.rates old hs nd' ns lu hw (by linarith) cnt with ok|drop
        · have ii : Inner s := by
            cases s with
            | tip e =>
              have ee := perm.length_eq
              simp only [T,BTree.labels,List.length_append,List.length_singleton] at ee
              have l := List.length_pos_of_mem i.rep_mem
              have r := List.length_pos_of_mem j.rep_mem
              omega
            | fork => trivial
          exact normalized (A:=A) ⟨ns,hs,nd',lu,ok⟩ ii hv hw hb near' size
        · exact pay_drop hv ih drop cnt nd' ns lu hw hb near' size
      have e : due R s w v b = due R T w v b := by funext U;rw [due,due,tableEq]
      rw [Account,e,cs] at proof
      exact proof

end
end DD.Outside

/-!
Additional contract for §1.2 of the long-stem revision.
Inside labels obey the group rows. The only extra condition on the
external label is its singleton rate. No independence is required
between the exterior and interior *leaf states*. All marks come from
the original common family of independent group clocks.
-/
namespace DD.Outside
open KSum Physical Normalize Clock Price Budget Twig Reduce Finset
noncomputable section
variable {V E ι : Type} [DecidableEq V] [DecidableEq E]
    {J : Finset ι} {G : ι → Finset V} {x : ι → ℝ}
    {H : Network V E} {c : E → ℝ} {t : BTree V} {r v : V} {R w b : ℝ}

theorem exterior (h : Rates J G x (labels t)) (one : mu J G x {v} = 1)
    (nd : t.labels.Nodup) (nt : t.Nonneg) (hw : 0 ≤ w) (hb : 0 ≤ b)
    (near : 10*b ≤ 3*(w+t.near)) (large : t.cost+w+b < R) :
    value J G x (due R t w v b) (insert v (labels t)) ≤ beta*(t.cost+w) := by
  let A : World V ι := ⟨J,G,x,labels t,h⟩
  exact across A v one R _ t le_rfl nd (Subset.refl _) nt w hw b hb near large

/-- A state specifies the missing leaves. The second component records
whether the outlet is bought. Without it only marked internal leaves can
serve as exits. Buying the outlet is billed if the outside leaf is marked. -/
def admissible (H : Network V E) (r : V) (B S : Finset V) (Q : Finset E × Bool) :=
  ∀ u ∈ B ∩ S, ∃ z ∈ (if Q.2 then insert r (B \ S) else B \ S), Reach H Q.1 u z

def invoice (c : E → ℝ) (v : V) (b : ℝ) (S : Finset V) (Q : Finset E × Bool) :=
  bill c Q.1 + if Q.2 then (if v ∈ S then 0 else b) else 0

theorem feasible (hc : ∀ e, 0 ≤ c e) (nt : t.Nonneg) (hw : 0 ≤ w) (hb : 0 ≤ b)
    (rt : t.Routed (Route H c)) (stem : Route H c r t.root w)
    (large : t.cost+w+b < R) (S : Finset V) :
    ∃ Q, admissible H r (labels t) S Q ∧ invoice c v b S Q ≤ due R t w v b S := by
  have positive := (add_nonneg (add_nonneg (cost_nonneg nt) hw) hb).trans_lt large
  have dec := (Twig.real hc positive nt rt S).edge stem hc hw
  have short := (due_le S v t R w hb).trans_lt large
  let P := (Twig.table R S t).edge w
  change min P.c (P.o + fee S v b) < R at short
  rcases le_total P.c (P.o + fee S v b) with close|use
  · rw [min_eq_left close] at short
    obtain ⟨F,le,serv⟩ := dec.closed short
    refine ⟨(F,false),serv,?_⟩
    change bill c F + 0 ≤ min P.c _
    rw [min_eq_left close,add_zero]
    exact le
  · rw [min_eq_right use] at short
    have need : P.o < R := (le_add_of_nonneg_right (charge_pos S v hb)).trans_lt short
    obtain ⟨F,le,serv⟩ := dec.opened need
    refine ⟨(F,true),serv,?_⟩
    change bill c F + fee S v b ≤ min P.c _
    rw [min_eq_right use]
    exact add_le_add le le_rfl

def cheapest (H : Network V E) (c : E → ℝ) (r v : V) (b : ℝ)
    (B S : Finset V) (Q : Finset E × Bool) :=
  admissible H r B S Q ∧ ∀ P, admissible H r B S P → invoice c v b S Q ≤ invoice c v b S P

theorem min_coverage [Fintype E] (hc : ∀ e, 0 ≤ c e) (nt : t.Nonneg)
    (hw : 0 ≤ w) (hb : 0 ≤ b) (rt : t.Routed (Route H c)) (stem : Route H c r t.root w)
    (large : t.cost+w+b < R) (S : Finset V) :
    ∃ Q, cheapest H c r v b (labels t) S Q ∧ invoice c v b S Q ≤ due R t w v b S := by
  classical
  obtain ⟨T,served,le⟩ := feasible (v:=v) hc nt hw hb rt stem large S
  let opts := (univ : Finset (Finset E × Bool)).filter (admissible H r (labels t) S)
  have ok : T ∈ opts := mem_filter.mpr ⟨mem_univ _,served⟩
  obtain ⟨Q,hQ,minQ⟩ := exists_min_image opts (invoice c v b S) ⟨_,ok⟩
  exact ⟨Q,⟨(mem_filter.mp hQ).2,fun P m => minQ P (mem_filter.mpr ⟨mem_univ _,m⟩)⟩,
    (minQ T ok).trans le⟩

/-- The actual per-mask optimal price, including any exit fee, obeys
the same integrated bound on the whole unbounded family of tree shapes. -/
theorem outside_charge [Fintype E] (hc : ∀ e, 0 ≤ c e)
    (h : Rates J G x (labels t)) (one : mu J G x {v} = 1)
    (nd : t.labels.Nodup) (nt : t.Nonneg) (hw : 0 ≤ w) (hb : 0 ≤ b)
    (near : 10*b ≤ 3*(w+t.near))
    (rt : t.Routed (Route H c)) (stem : Route H c r t.root w) :
    ∃ (buy : Finset V → Finset E × Bool) (z : ℝ),
      (∀ S, cheapest H c r v b (labels t) S (buy S)) ∧
      z ≤ beta * (t.cost+w) ∧
      Integrated (fun p => avg J G x (-Real.log p) (insert v (labels t))
          (fun S => invoice c v b S (buy S))) z := by
  classical
  let R := t.cost+w+b+1
  have l : t.cost+w+b < R := lt_add_one _
  choose buy opt quote using min_coverage (v:=v) hc nt hw hb rt stem l
  have clear : due R t w v b ∅ = 0 :=
    due_empty v ((add_nonneg (add_nonneg (cost_nonneg nt) hw) hb).trans l.le) nt hw hb
  have empty : invoice c v b ∅ (buy ∅) = 0 := by
    refine le_antisymm ((quote ∅).trans_eq clear) ?_
    apply add_nonneg (bill_nn hc _)
    split <;> simp [hb]
  let a : World V ι := ⟨J,G,x,labels t,h⟩
  have units : Cover J G x (insert v (labels t)) := extended a one
  have fv := integration (q:=fun S => invoice c v b S (buy S)) units (Subset.refl _) empty
  exact ⟨buy,_,opt,(univ_mono units (fun S _ => quote S) empty clear).trans
    (exterior h one nd nt hw hb near l),converted fv⟩

/-- A branch with no internal terminal request has no exit charge. -/
theorem empty_branch (hc : ∀ e, 0 ≤ c e) (hb : 0 ≤ b) (H : Network V E) (r v : V)
    (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) :
    (∀ S, cheapest H c r v b ∅ S (∅,false)) ∧
      Integrated (fun p => avg J G x (-Real.log p) {v}
          (fun S => invoice c v b S (∅,false))) 0 := by
  have zero (S : Finset V) : invoice c v b S (∅,false) = 0 := by simp [invoice,bill]
  constructor
  · intro S
    refine ⟨by simp [admissible],?_⟩
    intro P _
    rw [zero]
    apply add_nonneg (bill_nn hc _)
    split_ifs <;> simp [hb]
  · refine ⟨fun _ => 0,tendsto_const_nhds,rfl,?_⟩
    intro p _ _
    simp only [zero,avg_const,zero_div]
    exact hasDerivAt_const ..

end
end DD.Outside

#print DD.Twig.Rates
#print DD.Clock.Cover
#print DD.Reduce.fee
#print DD.Outside.admissible
#print DD.Outside.invoice
#print DD.Outside.cheapest
#check DD.Outside.single
#check DD.Outside.exterior
#check DD.Outside.outside_charge
#check DD.Outside.empty_branch
#print axioms DD.Outside.single
#print axioms DD.Outside.exterior
#print axioms DD.Outside.outside_charge
#print axioms DD.Outside.empty_branch
