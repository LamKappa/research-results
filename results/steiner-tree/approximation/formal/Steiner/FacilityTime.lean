import Steiner.Postorder
import Steiner.Serialization

/-! # Initialization of the red-count sweep -/
namespace KSum.BT

/-- A uniform evaluation program for a Boolean field. -/
abbrev FlagData (Γ : Scope) {A : Γ.I → Type} [∀ i, Enc (A i)] (r : ∀ i, A i → Bool) : Prop :=
  ∀ {Δ : Scope} (u : Sub Δ Γ) (a : ∀ i, A (u i)), Fast Δ a →
    Fast Δ (fun i => r (u i) (a i))

/-- A uniform evaluation program for a site fee. -/
abbrev FeeData (Γ : Scope) {A : Γ.I → Type} [∀ i, Enc (A i)] (φ : ∀ i, A i → ℚ) : Prop :=
  ∀ {Δ : Scope} (u : Sub Δ Γ) (a : ∀ i, A (u i)), Fast Δ a →
    Fast Δ (fun i => φ (u i) (a i))

variable {Γ Δ : Scope} {A : Γ.I → Type} [∀ i, Enc (A i)]
    {l : ∀ i, List (A i)} {a : ∀ i, A i} {r : ∀ i, A i → Bool} {φ : ∀ i, A i → ℚ}

theorem FlagData.via (h : FlagData Γ r) (u : Sub Δ Γ) :
    FlagData Δ (fun i => r (u i)) := fun v x hx => h (u.comp v) x hx

theorem FeeData.via (h : FeeData Γ φ) (u : Sub Δ Γ) :
    FeeData Δ (fun i => φ (u i)) := fun v x hx => h (u.comp v) x hx

theorem FeeData.apply (h : FeeData Γ φ) (ha : Fast Γ a) :
    Fast Γ (fun i => φ i (a i)) := h (Sub.ident Γ) _ ha

namespace Fast

theorem qneg {x : Γ.I → ℚ} (h : Fast Γ x) : Fast Γ (fun i => -x i) :=
  ((const (0 : ℚ)).qsub h).congr fun _ => zero_sub _

theorem qabs {x : Γ.I → ℚ} (h : Fast Γ x) : Fast Γ (fun i => |x i|) := by
  apply (Fast.ite ((const (0 : ℚ)).qle h) h h.qneg).congr
  intro i
  split
  · exact (abs_of_nonneg (by assumption)).symm
  · exact (abs_of_neg (lt_of_not_ge (by assumption))).symm

theorem qmax {x y : Γ.I → ℚ} (hx : Fast Γ x) (hy : Fast Γ y) :
    Fast Γ (fun i => max (x i) (y i)) :=
  (Fast.ite (hx.qle hy) hy hx).congr fun _ => (max_def _ _).symm

theorem kruskalOrder {L : Γ.I → Type} [∀ i, LinearOrder (L i)]
    (hl : Fast Γ l) (w : ∀ i, A i → L i)
    (hw : ∀ {Δ : Scope} (u : Sub Δ Γ) (x y : ∀ i, A (u i)), Fast Δ x → Fast Δ y →
      (∀ i, x i ∈ l (u i)) → (∀ i, y i ∈ l (u i)) →
      Fast Δ (fun i => decide (w (u i) (x i) ≤ w (u i) (y i)))) :
    Fast Γ (fun i => Kruskal.order (w i) (l i)) := by
  apply hl.mergeSort (fun i x y => decide (w i y ≤ w i x))
  · intro Δ u x y hx hy mx my
    exact hw u y x hy hx my mx
  · intro i x _ y _ z _ h k
    exact decide_eq_true ((of_decide_eq_true k).trans (of_decide_eq_true h))
  · intro i x _ y _
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _

theorem order (hl : Fast Γ l) (w : ∀ i, A i → ℚ)
    (hw : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, A (u i)), Fast Δ x →
      (∀ i, x i ∈ l (u i)) → Fast Δ (fun i => w (u i) (x i))) :
    Fast Γ (fun i => Kruskal.order (w i) (l i)) :=
  hl.kruskalOrder w (fun u x y hx hy mx my => (hw u x hx mx).qle (hw u y hy my))

end Fast

namespace SeedOrder

private theorem radius_cap {E : Type} (c : E → ℚ) (s : List E) (n : ℕ)
    (h : ∀ e ∈ s, size (c e) ≤ n) : size (ExactMST.radius c s) ≤ n+9 := by
  induction s with
  | nil => rw [ExactMST.radius,BitSizes.zero_size]; omega
  | cons a s ih =>
    have ha : size |c a| ≤ n := by
      rcases le_total 0 (c a) with hp | hp
      · rw [abs_of_nonneg hp]
        exact h a List.mem_cons_self
      · rw [abs_of_nonpos hp,BitSizes.neg_size]
        exact h a List.mem_cons_self
    have ht := ih fun e he => h e (List.mem_cons_of_mem _ he)
    rw [ExactMST.radius,max_def]
    split <;> omega

theorem radius (hl : Fast Γ l) (hφ : FeeData Γ φ) :
    Fast Γ (fun i => ExactMST.radius (φ i) (l i)) := by
  let f := fun (i : Γ.I) (x : A i) (z : ℚ) => max |φ i x| z
  have eq (i : Γ.I) (s : List (A i)) :
      s.foldr (f i) 0 = ExactMST.radius (φ i) s := by
    induction s with
    | nil => rfl
    | cons a s ih => rw [List.foldr_cons,ih,ExactMST.radius]
  obtain ⟨m,hm,hb⟩ := hl.pointwiseSize φ (fun u x hx _ => hφ u x hx)
  have cap : Fast.SuffixBound Γ l (fun _ => 0) f := by
    refine ⟨_,hm.plus 9,?_⟩
    intro i s hs
    rw [eq]
    exact radius_cap _ _ _ (fun e he => hb i e (hs.subset he))
  apply (hl.foldr (Fast.const 0) f cap ?_).congr (fun i => eq i _)
  intro Δ u x z hx hz _ _
  exact (hφ u x hx).qabs.qmax hz

theorem start (hl : Fast Γ l) (hφ : FeeData Γ φ) :
    Fast Γ (fun i => ExactMST.start (l i) (φ i)) :=
  (((Fast.const (2 : ℚ)).qmul (radius hl hφ)).qadd (Fast.const 1)).qneg

theorem sorted (hl : Fast Γ l) (hφ : FeeData Γ φ) (hr : FlagData Γ r) :
    Fast Γ (fun i => Kruskal.order
      (ExactMST.price (r i) (φ i) (ExactMST.start (l i) (φ i))) (l i)) := by
  apply hl.order (fun i => ExactMST.price (r i) (φ i) (ExactMST.start (l i) (φ i)))
  intro Δ u x hx _
  exact (hφ u x hx).qadd ((hr u x hx).cond ((start hl hφ).via u) (Fast.const 0))

theorem count [∀ i, DecidableEq (A i)] (hl : Fast Γ l) (hr : FlagData Γ r) :
    Fast Γ (fun i => ExactMST.count (r i) (l i).toFinset) := by
  apply (hl.filter r (fun u x hx _ => hr u x hx)).toFinset.card.congr
  intro i
  rw [List.toFinset_filter]
  rfl

end SeedOrder

theorem GraphData.initial {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ} {red : ∀ i, E i → Bool}
    {T : ∀ i, Finset (V i)} {es : ∀ i, List (E i)}
    (h : GraphData Γ G c) (hr : FlagData Γ red) (ht : Fast Γ T) (he : Fast Γ es) :
    Fast Γ (fun i => ExactMST.initial (G i) (T i) (es i) (red i) (c i)) :=
  (h.scan (ht.card.nsub (Fast.const 1)) Fast.nil (SeedOrder.sorted he h.price hr)).dedup

end KSum.BT

/-! Binary coding and access operations for physical facility atoms. -/
namespace KSum.BT
open Facility

instance {V E : Type} [Enc V] [Enc E] : Enc (Atom V E) where
  put x := put (x.ends,x.site,x.route)
  inj := by
    rintro ⟨e,v,p⟩ ⟨f,w,r⟩ h
    obtain ⟨he,hrest⟩ := Prod.mk.inj (Enc.inj h)
    obtain ⟨hv,hp⟩ := Prod.mk.inj hrest
    change e = f at he
    change v = w at hv
    change p = r at hp
    rw [he,hv,hp]

namespace Fast
variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    {a : ∀ i, Atom (V i) (E i)} {u : ∀ i, Option (V i) × Option (V i)}
    {v : ∀ i, V i} {p : ∀ i, List (E i)} {J : ∀ i, Finset (V i)}
    {φ : ∀ i, V i → ℚ} {c : ∀ i, E i → ℚ}

theorem atom (hu : Fast Γ u) (hv : Fast Γ v) (hp : Fast Γ p) :
    Fast Γ (fun i => Atom.mk (u i) (v i) (p i)) :=
  (hu.pair (hv.pair hp)).of_put fun _ => rfl

theorem ends (ha : Fast Γ a) : Fast Γ (fun i => (a i).ends) := ha.raw.atom .fst
theorem site (ha : Fast Γ a) : Fast Γ (fun i => (a i).site) := (ha.raw.atom .snd).atom .fst
theorem route (ha : Fast Γ a) : Fast Γ (fun i => (a i).route) := (ha.raw.atom .snd).atom .snd

theorem isNone {o : ∀ i, Option (V i)} (ho : Fast Γ o) :
    Fast Γ (fun i => (o i).isNone) :=
  ho.isSome.bnot.congr fun i => by cases o i <;> rfl

theorem color (ha : Fast Γ a) : Fast Γ (fun i => Facility.color (a i)) :=
  ha.ends.fst.isNone.bor ha.ends.snd.isNone

theorem support [∀ i, DecidableEq (E i)] (ha : Fast Γ a) :
    Fast Γ (fun i => Facility.support (a i)) := ha.route.toFinset

theorem opening (ha : Fast Γ a) (hφ : FeeData Γ φ) :
    Fast Γ (fun i => Facility.opening (φ i) (a i)) :=
  ha.color.cond (hφ.apply ha.site) (const 0)

theorem charge [∀ i, DecidableEq (E i)] (ha : Fast Γ a) (hc : FeeData Γ c)
    (hφ : FeeData Γ φ) : Fast Γ (fun i => Facility.charge (c i) (φ i) (a i)) :=
  (ha.support.sum c (fun u x hx _ => hc u x hx)).qadd (ha.opening hφ)

variable [∀ i, DecidableEq (V i)]

theorem clients (hj : Fast Γ J) : Fast Γ (fun i => Facility.clients (J i)) := by
  have hw := hj.setList.map (fun _ => Option.some) (fun _ _ hx _ => hx.some)
  apply hw.toFinset.congr
  intro i
  ext v
  simp [Facility.clients]

theorem ground (hj : Fast Γ J) : Fast Γ (fun i => Facility.ground (J i)) := by
  apply (Fast.none.cons hj.clients.setList).toFinset.congr
  intro i
  rw [List.toFinset_cons,canonical_toFinset]
  rfl

end Fast
end KSum.BT

/-!
# The red-penalty sweep as a bounded iteration

At each step a complete list of tested exchanges is computed on the live
tree. The list of selected IDs either becomes absent or gains at most one
ID from the original pool. This gives a space bound without assuming
feasibility, optimality or even that the starting list is a tree.
-/

namespace KSum.BT
namespace SeedSweep
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Network V E) (es : List E) (r : E → Bool) (c : E → ℚ)

def advance (z : Option (List E)) : Option (List E) :=
  z.bind fun fs => (ExactMST.choose G es r c fs).map fun p =>
    p.2 :: ExactMST.remaining fs p.1

theorem descend_iter (n : ℕ) (fs : List E) :
    ExactMST.descend G es r c n fs = (advance G es r c)^[n] (some fs) := by
  induction n generalizing fs with
  | zero => rfl
  | succ n ih =>
    rw [ExactMST.descend, Function.iterate_succ_apply]
    cases he : ExactMST.choose G es r c fs with
    | none =>
      have ho : advance G es r c (some fs) = none := by simp [advance,he]
      rw [ho]
      exact (Function.iterate_fixed (f := advance G es r c) (x := none) rfl n).symm
    | some p =>
      obtain ⟨a,b⟩ := p
      have ho : advance G es r c (some fs) = some (b :: ExactMST.remaining fs a) := by
        simp [advance,he]
      rw [ho]
      exact ih _

theorem advance_size [Enc E] (z : Option (List E)) :
    size (advance G es r c z) ≤ size z + (2 + size es) := by
  cases z with
  | none => simp [advance]
  | some fs =>
    simp only [advance, Option.bind_some]
    cases he : ExactMST.choose G es r c fs with
    | none => simp; omega
    | some p =>
      obtain ⟨a,b⟩ := p
      unfold ExactMST.choose at he
      have hb := (ExactMST.mem_offers.mp (List.argmin_mem he)).2.1
      have hw := size_mem (List.mem_toFinset.mp hb)
      have hs : size (ExactMST.remaining fs a) ≤ size fs :=
        size_sublist List.filter_sublist
      simp only [Option.map_some,size_some,size_cons]
      omega

theorem iterate_size [Enc E] (fs : List E) (n : ℕ) :
    size ((advance G es r c)^[n] (some fs)) ≤
      size (some fs) + n * (2 + size es) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    exact (advance_size G es r c _).trans (by omega)

end SeedSweep

variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, DecidableEq (E i)] {fs es : ∀ i, List (E i)} {a : ∀ i, E i}

theorem Fast.remaining (hf : Fast Γ fs) (ha : Fast Γ a) :
    Fast Γ (fun i => ExactMST.remaining (fs i) (a i)) :=
  hf.filter (fun i e => decide (e ≠ a i)) (fun u _ he _ => (he.eq (ha.via u)).decideNot)

namespace GraphData
variable [∀ i, DecidableEq (V i)] {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ}
    {red : ∀ i, E i → Bool} {z : ∀ i, Option (List (E i))}
    {n q : Γ.I → ℕ} {T : ∀ i, Finset (V i)}

theorem exactOffers (h : GraphData Γ G c) (hr : FlagData Γ red)
    (he : Fast Γ es) (hf : Fast Γ fs) :
    Fast Γ (fun i => ExactMST.offers (G i) (es i) (red i) (fs i)) := by
  have hp := hf.flatMap (fun i a => (es i).map fun b => (a,b)) (by
    intro Δ u a ha _
    exact (he.via u).map (fun i b => (a i,b)) (fun v _ hb _ => (ha.via v).pair hb))
  unfold ExactMST.offers
  apply hp.filter
  intro Δ u p hpair _
  have ha := hpair.fst
  have hb := hpair.snd
  have hr₁ := (hr u _ ha).eq (Fast.const true)
  have hr₂ := (hr u _ hb).eq (Fast.const false)
  have hn := ((hf.via u).mem hb).decideNot
  have hend := h.ends u _ hb
  have hl := (h.via u).labelEq ((hf.via u).remaining ha) hend.fst hend.snd
  exact hr₁.decideAnd (hr₂.decideAnd (hn.decideAnd hl.decideNot))

theorem exactChoose (h : GraphData Γ G c) (hr : FlagData Γ red)
    (he : Fast Γ es) (hf : Fast Γ fs) :
    Fast Γ (fun i => ExactMST.choose (G i) (es i) (red i) (c i) (fs i)) :=
  (h.exactOffers hr he hf).argmin (fun i p => c i p.2 - c i p.1)
    (fun u _ hp _ => (h.price u _ hp.snd).qsub (h.price u _ hp.fst))

theorem advance (h : GraphData Γ G c) (hr : FlagData Γ red) (he : Fast Γ es)
    (hz : Fast Γ z) :
    Fast Γ (fun i => SeedSweep.advance (G i) (es i) (red i) (c i) (z i)) := by
  unfold SeedSweep.advance
  apply hz.optionBind
  intro Δ u l hl _
  have hchoose := (h.via u).exactChoose (red := fun i => red (u i)) (fun v a ha => hr (u.comp v) a ha) (he.via u) hl
  apply hchoose.optionMap
  intro Θ v p hp _
  exact hp.snd.cons ((hl.via v).remaining hp.fst)

theorem descend (h : GraphData Γ G c) (hr : FlagData Γ red) (he : Fast Γ es)
    (hf : Fast Γ fs) (hn : Fast Γ n) (sn : Small Γ n) :
    Fast Γ (fun i => ExactMST.descend (G i) (es i) (red i) (c i) (n i) (fs i)) := by
  let z := fun (i : Γ.I) (j : ℕ) =>
    (SeedSweep.advance (G i) (es i) (red i) (c i))^[j] (some (fs i))
  have cap : Fast.IterBound Γ n z := by
    refine ⟨_,hf.some.space.add (sn.mul ((Poly.const 2).add he.space)),?_⟩
    intro i j hj
    apply (SeedSweep.iterate_size _ _ _ _ _ _).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  apply (hn.iter sn z hf.some cap ?_).congr (fun _ => (SeedSweep.descend_iter ..).symm)
  intro Δ u j _ _ hz
  apply ((h.via u).advance (red := fun i => red (u i)) (fun v a ha => hr (u.comp v) a ha) (he.via u) hz).congr
  intro i
  exact (Function.iterate_succ_apply' _ _ _).symm

theorem exactMST (h : GraphData Γ G c) (hr : FlagData Γ red) (ht : Fast Γ T)
    (he : Fast Γ es) (hq : Fast Γ q) :
    Fast Γ (fun i => ExactMST.solve (G i) (T i) (es i) (red i) (c i) (q i)) := by
  have hf := h.initial hr ht he
  have hc := SeedOrder.count hf hr
  have hn := hc.nsub hq
  have sn : Small Γ (fun i => ExactMST.count (red i)
      (ExactMST.initial (G i) (T i) (es i) (red i) (c i)).toFinset - q i) :=
    he.listLength.mono (fun _ => (ExactMST.sweep_length ..).trans (min_le_right ..))
  have hd := h.descend hr he hf hn sn
  have htest := (hf.toFinset.card.eq (ht.card.nsub (Fast.const 1))).decideAnd (hq.nle hc)
  exact Fast.ite htest hd Fast.none

end GraphData
end KSum.BT

/-!
# From physical paths to all initial facility trees

The loop range is bounded by the explicit client list even for a large
binary budget. The exact-red search uses the same shortest-path records,
costs and opening fees as the functional solver.
-/
namespace KSum.BT
open Facility

variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, DecidableEq (V i)] {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ}
    {φ : ∀ i, V i → ℚ} {es : ∀ i, List (E i)} {js ws : ∀ i, List (V i)}
    {k q : Γ.I → ℕ}

theorem Fast.countLimit (hj : Fast Γ js) (hw : Fast Γ ws) (hk : Fast Γ k) :
    Fast Γ (fun i => Facility.countLimit (js i) (ws i) (k i)) :=
  hk.nmin (hj.toFinset.card.nmin hw.toFinset.card)

theorem Fast.countLimit_bound (hj : Fast Γ js) (ws : ∀ i, List (V i)) (k : Γ.I → ℕ) :
    Small Γ (fun i => Facility.countLimit (js i) (ws i) (k i)) :=
  hj.toFinset.cardBound.mono fun _ => (min_le_right ..).trans (min_le_left ..)

theorem FeeData.feesOn (hφ : FeeData Γ φ) (hw : Fast Γ ws) :
    FeeData Γ (fun i => Facility.feesOn (ws i) (φ i)) :=
  fun u x hx => Fast.ite ((hw.via u).mem hx) (hφ u x hx) (Fast.const 0)

namespace GraphData

theorem seedPool (h : GraphData Γ G c) (he : Fast Γ es) (hj : Fast Γ js) (hw : Fast Γ ws) :
    Fast Γ (fun i => Facility.seedPool (G i) (es i) (c i) (js i) (ws i)) := by
  have hclient := hj.map (fun _ j => (some j,j)) (fun _ _ hx _ => hx.some.pair hx)
  have hsite := hw.map (fun i f => ((none : Option (V i)),f))
    (fun _ _ hx _ => Fast.none.pair hx)
  let connect := fun (i : Γ.I) (a : Option (V i) × V i) (y : V i) =>
    if a.1 = some y then none else
      (Distance.shortest (G i) (es i) (c i) a.2 y).map
        (fun p => Atom.mk (a.1,some y) a.2 p.2)
  apply (hclient.append hsite).flatMap (fun i a => (js i).filterMap (connect i a))
  intro Δ u a ha _
  apply (hj.via u).filterMap (fun i => connect (u i) (a i))
  intro Θ v y hy _
  have hsrc := ha.via v
  have htest := hsrc.fst.eq hy.some
  have hr := (h.via (u.comp v)).shortest (he.via (u.comp v)) hsrc.snd hy
  apply Fast.ite htest Fast.none
  apply hr.optionMap
    (fun i p => Atom.mk ((a (v i)).1,some (y i)) (a (v i)).2 p.2)
  intro Ξ w p hp _
  exact Fast.atom ((hsrc.fst.via w).pair (hy.via w).some) (hsrc.snd.via w) hp.snd

variable [∀ i, DecidableEq (E i)]

omit [∀ i, DecidableEq (V i)] in
theorem atoms (h : GraphData Γ G c) (hφ : FeeData Γ φ) :
    GraphData Γ (fun i => Facility.graph (V i) (E i)) (fun i => Facility.charge (c i) (φ i)) := by
  constructor
  · exact fun _ _ ha => ha.ends
  · intro Δ u a ha
    exact ha.charge (c := fun i => c (u i)) (φ := fun i => φ (u i))
      (fun v e hv => h.price (u.comp v) e hv) (fun v x hx => hφ (u.comp v) x hx)

theorem seed (h : GraphData Γ G c) (hφ : FeeData Γ φ) (he : Fast Γ es)
    (hj : Fast Γ js) (hw : Fast Γ ws) (hq : Fast Γ q) :
    Fast Γ (fun i => Facility.seed (G i) (es i) (c i) (φ i) (js i) (ws i) (q i)) :=
  (h.atoms hφ).exactMST (red := fun _ => Facility.color) (fun _ _ ha => ha.color)
    hj.toFinset.ground (h.seedPool he hj hw) hq

theorem starts (h : GraphData Γ G c) (hφ : FeeData Γ φ) (he : Fast Γ es)
    (hj : Fast Γ js) (hw : Fast Γ ws) (hk : Fast Γ k) :
    Fast Γ (fun i => Facility.starts (G i) (es i) (c i) (φ i) (js i) (ws i) (k i)) := by
  have hc := (hj.countLimit hw hk).nadd (Fast.const 1)
  have hs := (hj.countLimit_bound ws k).plus 1
  apply (hc.range hs).filterMap (fun i => Facility.seed (G i) (es i) (c i) (φ i) (js i) (ws i))
  intro Δ u q hq _
  exact (h.via u).seed (φ := fun i => φ (u i))
    (fun v x hx => hφ (u.comp v) x hx) (he.via u) (hj.via u) (hw.via u) hq

end GraphData

/-! Output operations use the same price and fee access as initialization.
The objective compares the union of physical routes and distinct sites. -/
namespace Fast
variable [∀ i, DecidableEq (E i)]
    {fs : ∀ i, List (Atom (V i) (E i))} {z : ∀ i, List (E i) × List (V i)}
    {zs : ∀ i, List (List (E i) × List (V i))}

theorem facilityDecode (hf : Fast Γ fs) : Fast Γ (fun i => Facility.decode (fs i)) := by
  have hp := hf.flatMap (fun _ => Atom.route) (fun _ _ ha _ => ha.route)
  have hr := hf.filter (fun _ => Facility.color) (fun _ _ ha _ => ha.color)
  have hw := hr.map (fun _ => Atom.site) (fun _ _ ha _ => ha.site)
  exact hp.dedup.pair hw.dedup

theorem facilityOutcome (hz : Fast Γ z) (hc : FeeData Γ c) (hφ : FeeData Γ φ) :
    Fast Γ (fun i => Facility.outcomeCost (c i) (φ i) (z i)) :=
  (hz.fst.toFinset.sum c (fun u x hx _ => hc u x hx)).qadd
    (hz.snd.toFinset.sum φ (fun u x hx _ => hφ u x hx))

theorem facilitySelect (hs : Fast Γ zs) (hc : FeeData Γ c) (hφ : FeeData Γ φ) :
    Fast Γ (fun i => Facility.select (c i) (φ i) (zs i)) := by
  let score := fun (i : Γ.I) => Facility.outcomeCost (c i) (φ i)
  let choose := fun (i : Γ.I) z => Best.choose (score i) z (zs i).tail
  have eq (i : Γ.I) : (zs i).head?.map (choose i) =
      Facility.select (c i) (φ i) (zs i) := by
    unfold choose score
    cases zs i <;> rfl
  apply (hs.head?.optionMap choose ?_).congr eq
  intro Δ u z hz _
  apply (hs.tail.via u).choose hz (fun i => score (u i))
  intro Θ v a ha _
  exact ha.facilityOutcome (c := fun i => c (u (v i))) (φ := fun i => φ (u (v i)))
    (fun t e he => hc ((u.comp v).comp t) e he)
    (fun t f hf => hφ ((u.comp v).comp t) f hf)

end Fast
end KSum.BT

/-!
# Fixed-height facility menus

The height fixes only the number of nested shape-building stages.
Every list of vertices, clients, candidate facilities and edges belongs
to the input. There is no bound on the number of facilities to select.
-/
namespace KSum.BT
open Facility BTree

variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ} {es : ∀ i, List (E i)}
    {vs js ws : ∀ i, List (V i)} {t : ∀ i, Shape (Option (V i))}
    {q : ∀ i, Bool × V i} {f : ∀ i, V i}

namespace Fast

theorem menuLeaves (hj : Fast Γ js) :
    Fast Γ (fun i => Menu.leaves (js i)) :=
  hj.map (fun _ j => Shape.leaf (Option.some j)) (fun _ _ hx _ => hx.some.shapeLeaf)

theorem menuShapes (hv : Fast Γ vs) (hj : Fast Γ js) (h : ℕ) :
    Fast Γ (fun i => Menu.shapes (vs i) (js i) h) := by
  induction h with
  | zero => exact hj.menuLeaves
  | succ h ih =>
    simp only [Menu.shapes]
    apply hj.menuLeaves.append
    apply hv.flatMap
    intro Δ u x hx _
    apply (ih.via u).flatMap
    intro Θ v l hl _
    apply (ih.via (u.comp v)).map
    intro Ξ w r hr _
    exact (hx.via (v.comp w)).some.shapeJoin (hl.via w) hr

theorem menuModes (hv : Fast Γ vs) (hw : Fast Γ ws) :
    Fast Γ (fun i => Menu.modes (vs i) (ws i)) :=
  (hv.map (fun _ f => (false,f)) (fun _ _ hf _ => (const false).pair hf)).append
    (hw.map (fun _ f => (true,f)) (fun _ _ hf _ => (const true).pair hf))

theorem menuPlace (hq : Fast Γ q) (ht : Fast Γ t) :
    Fast Γ (fun i => Menu.place (q i).1 (q i).2 (t i)) :=
  hq.fst.cond (hq.snd.some.shapeJoin (Fast.none (A := V)).shapeLeaf ht) ht

variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {z : ∀ i, Menu.Pool (V i) (E i)} {j : ∀ i, Menu.Link (V i)}

theorem menuAtom (hf : Fast Γ f) (hz : Fast Γ z) (hj : Fast Γ j) :
    Fast Γ (fun i => Menu.atom (f i) (z i) (j i)) :=
  Fast.atom hj hf ((hz.snd.lookup hj).filterMap (fun _ => id) (fun _ _ ha _ => ha))

theorem menuUnpack (hf : Fast Γ f) (hz : Fast Γ z) :
    Fast Γ (fun i => Menu.unpack (f i) (z i)) :=
  hz.fst.map (fun i => Menu.atom (f i) (z i)) (fun u _ hj _ =>
    (hf.via u).menuAtom (hz.via u) hj)

end Fast

namespace GraphData
variable [∀ i, DecidableEq (V i)]
    {a : ∀ i, Atom (V i) (E i)} {fs : ∀ i, List (Atom (V i) (E i))}

theorem goodTest (g : GraphData Γ G c) (hj : Fast Γ js) (hw : Fast Γ ws)
    (ha : Fast Γ a) :
    Fast Γ (fun i => Menu.goodTest (G i) (js i) (ws i) (a i)) := by
  have hg := hj.toFinset.ground
  have hf : Fast Γ (fun i => decide (Facility.color (a i) = true → (a i).site ∈ (ws i).toFinset)) := by
    apply (ha.color.bnot.bor (hw.toFinset.setMem ha.site)).congr
    intro i
    apply Bool.eq_iff_iff.mpr
    simp [imp_iff_not_or]
  have hl := g.labelEq ha.route (ha.ends.fst.getD ha.site) (ha.ends.snd.getD ha.site)
  exact (hg.setMem ha.ends.fst).decideAnd
    ((hg.setMem ha.ends.snd).decideAnd (hf.decideAnd hl))

theorem accept (g : GraphData Γ G c) (hj : Fast Γ js) (hw : Fast Γ ws)
    (h : ℕ) (hs : Fast Γ fs) :
    Fast Γ (fun i => Menu.accept (G i) (js i) (ws i) h (fs i)) :=
  (((Fast.const 0).nlt hs.length).decideAnd (hs.length.nle (Fast.const (2^h)))).band
    (hs.all (fun i => Menu.goodTest (G i) (js i) (ws i))
      (fun u _ ha _ => (g.via u).goodTest (hj.via u) (hw.via u) ha))

variable [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]

theorem pools (g : GraphData Γ G c)
    (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (de : Fast Γ (fun i => (Finset.univ : Finset (E i))))
    (he : Fast Γ es) (hq : Fast Γ q) (ht : Fast Γ t) (h : ℕ)
    (hh : ∀ i, (t i).height ≤ h) :
    Fast Γ (fun i => Menu.pools (G i) (es i) (c i) (q i) (t i)) := by
  have gen := (g.aux hq.snd).generate dv.domOpt de.domOpt he.auxEdges
    (hq.menuPlace ht) (Height.constant (h+1))
    (fun i => Menu.place_height (hh i) (q i).1 (q i).2)
  exact gen.map (fun i => Menu.unpack (q i).2)
    (fun u _ hz _ => (hq.snd.via u).menuUnpack hz)

theorem menu (g : GraphData Γ G c)
    (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (de : Fast Γ (fun i => (Finset.univ : Finset (E i))))
    (he : Fast Γ es) (hv : Fast Γ vs) (hj : Fast Γ js) (hw : Fast Γ ws) (h : ℕ) :
    Fast Γ (fun i => Facility.menu (G i) (es i) (c i) (vs i) (js i) (ws i) h) := by
  have hs := hv.menuShapes hj h
  have modes := hv.menuModes hw
  have blocks := modes.flatMap (fun i z => (Menu.shapes (vs i) (js i) h).flatMap
      (Menu.pools (G i) (es i) (c i) z)) (by
    intro Δ u z hz _
    apply (hs.via u).flatMap
    intro Θ v a ha hm
    let w := u.comp v
    exact (g.via w).pools (dv.via w) (de.via w) (he.via w) (hz.via v) ha h
      (fun i => Menu.shape_height (hm i)))
  exact blocks.filter (fun i => Menu.accept (G i) (js i) (ws i) h)
    (fun u _ ha _ => (g.via u).accept (hj.via u) (hw.via u) h ha)

end GraphData
end KSum.BT

/-!
# Operations for the hard-budget search

Every input field is either a computed finite object or has a uniform
access program on every substitution. In particular witness IDs need
not form a finite type. The parameter p is fixed for the search family.
-/
namespace KSum.BT

open KSum.Balanced

structure SearchData (Γ : Scope) {V E W : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, Enc (W i)]
    (m : ∀ i, Search.Data (V i) (E i) (W i)) (p : ℕ) : Prop where
  graph : GraphData Γ (fun i => (m i).G) (fun _ _ => 0)
  target : Fast Γ (fun i => (m i).T)
  redSet : Fast Γ (fun i => (m i).R)
  arity : ∀ i, (m i).p = p
  menu : Fast Γ (fun i => (m i).menu)
  pool : Fast Γ (fun i => (m i).pool)
  price : FeeData Γ (fun i => (m i).price)
  paths : ∀ {Δ : Scope} (u : Sub Δ Γ) (e : ∀ i, E (u i)), Fast Δ e →
    Fast Δ (fun i => (m (u i)).paths (e i))
  fee : FeeData Γ (fun i => (m i).fee)

variable {Γ Δ : Scope} {V E W : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, Enc (W i)]
    {m : ∀ i, Search.Data (V i) (E i) (W i)} {p : ℕ}

theorem SearchData.via (h : SearchData Γ m p) (u : Sub Δ Γ) :
    SearchData Δ (fun i => m (u i)) p :=
  ⟨h.graph.via u, h.target.via u, h.redSet.via u, fun i => h.arity (u i),
    h.menu.via u, h.pool.via u,
    fun v x hx => h.price (u.comp v) x hx, fun v x hx => h.paths (u.comp v) x hx,
    fun v x hx => h.fee (u.comp v) x hx⟩

namespace Fast

/-- The insertion/deletion limits are fixed numbers, not exponents that
depend on the current input. This directly compiles the actual joins. -/
theorem joins {ls : ∀ i, List (List (E i))} (hl : Fast Γ ls) (b : ℕ) :
    Fast Γ (fun i => Search.joins (ls i) b) := by
  induction b with
  | zero => exact Fast.nil.singleton
  | succ b ih =>
    let f := fun (i : Γ.I) (s : List (E i)) => (Search.joins (ls i) b).map fun t => s ++ t
    refine ih.append (hl.flatMap f ?_)
    intro Δ u x hx _
    exact (ih.via u).map (fun i t => x i ++ t)
      (fun v _ ht _ => (hx.via v).append ht)

variable [∀ i, DecidableEq (E i)]

theorem install {l a d : ∀ i, List (E i)} (hl : Fast Γ l) (ha : Fast Γ a) (hd : Fast Γ d) :
    Fast Γ (fun i => Search.install (l i) (a i) (d i)) :=
  ((hl.filter (fun i j => decide (j ∉ d i))
    (fun u _ hx _ => ((hd.via u).mem hx).decideNot)).append ha).dedup

theorem redCount {r t : ∀ i, Finset (E i)} (hr : Fast Γ r) (ht : Fast Γ t) :
    Fast Γ (fun i => red (r i) (t i)) :=
  (ht.inter hr).card

end Fast

namespace GraphData

variable [∀ i, DecidableEq (V i)] {G : ∀ i, Network (V i) (E i)}
    {c : ∀ i, E i → ℚ} {T : ∀ i, Finset (V i)}
    {l : ∀ i, List (E i)} {U : ∀ i, Finset (E i)}

theorem nodes (h : GraphData Γ G c) (hu : Fast Γ U) :
    Fast Γ (fun i => Balanced.nodes (G i) (U i)) := by
  apply hu.biUnion
  intro Δ u e he _
  have endpoints := h.ends u e he
  exact endpoints.snd.setSingleton.insert endpoints.fst

theorem linked (h : GraphData Γ G c) (ht : Fast Γ T) (hl : Fast Γ l) :
    Fast Γ (fun i => decide (∀ x ∈ T i, ∀ y ∈ T i,
      Kruskal.label (Kruskal.mergers (G i) (l i)) x =
      Kruskal.label (Kruskal.mergers (G i) (l i)) y)) := by
  have marked := h.mergers hl
  apply ht.setAll
  intro Δ u x hx _
  apply (ht.via u).setAll
  intro Θ v y hy _
  have labels := marked.via (u.comp v)
  exact (labels.label (hx.via v)).eq (labels.label hy)

theorem treeTest [∀ i, DecidableEq (E i)] (h : GraphData Γ G c)
    (ht : Fast Γ T) (hl : Fast Γ l) :
    Fast Γ (fun i => Search.treeTest (G i) (T i) (l i)) := by
  unfold Search.treeTest
  refine Fast.band (hl.all _ ?_) (((h.nodes hl.toFinset).subset ht).decideAnd (h.linked ht hl))
  intro Δ u e he _
  have del := (hl.via u).filter (fun i x => decide (x ≠ e i))
    (fun v _ hx _ => (hx.eq (he.via v)).decideNot)
  have endpoints := h.ends u e he
  exact ((h.via u).labelEq del endpoints.fst endpoints.snd).decideNot

end GraphData
end KSum.BT

/-!
# One measured search step

Enumerate the actual bounded insertion and deletion sequences. Each
candidate is tested by the executable bridge and merger tests. Its
harmonic charges and the incumbent bill use original physical supports
and exact rational fees.
-/

namespace KSum.BT.SearchData
open KSum.Balanced

variable {Γ : Scope} {V E W : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, Enc (W i)]
    {m : ∀ i, Search.Data (V i) (E i) (W i)} {p : ℕ} {l : ∀ i, List (E i)}
    [∀ i, DecidableEq (E i)]

theorem raw (h : SearchData Γ m p) (hl : Fast Γ l) :
    Fast Γ (fun i => Search.raw (m i) (l i)) := by
  let dels := fun i => Search.joins ((l i).map fun j => [j]) (p * (p + 1))
  have hd : Fast Γ dels :=
    (hl.map (fun _ j => [j]) (fun _ _ hx _ => hx.singleton)).joins (p * (p+1))
  let combine := fun (i : Γ.I) (a : List (E i)) =>
    (dels i).map (fun d => Search.install (l i) a d)
  apply ((h.menu.joins (p+1)).flatMap combine ?_).congr
  · intro i
    rw [Search.raw, h.arity i]
  · intro Δ u a ha _
    apply (hd.via u).map
    intro Θ v d hv _
    exact (hl.via (u.comp v)).install (ha.via v) hv

theorem proposals [∀ i, DecidableEq (V i)] (h : SearchData Γ m p) (hl : Fast Γ l) :
    Fast Γ (fun i => Search.proposals (m i) (l i)) := by
  apply (h.raw hl).filter
  intro Δ u a ha _
  have k := h.via u
  have ca := k.redSet.redCount ha.toFinset
  have co := k.redSet.redCount (hl.via u).toFinset
  exact (k.graph.treeTest k.target ha).band ((ca.eq co).decideAnd
    (ha.toFinset.card.eq (hl.via u).toFinset.card))

variable [∀ i, DecidableEq (W i)]

theorem users (h : SearchData Γ m p) (hl : Fast Γ l) {w : ∀ i, W i} (hw : Fast Γ w) :
    Fast Γ (fun i => Ledger.users (m i).paths (l i).toFinset (w i)) :=
  hl.toFinset.setFilter (fun i e => w i ∈ (m i).paths e)
    (fun u e he _ => (h.paths u e he).setMem (hw.via u))

omit [∀ i, DecidableEq (W i)] in
theorem charges (h : SearchData Γ m p) (hl : Fast Γ l) :
    Fast Γ (fun i => ∑ j ∈ (l i).toFinset, (m i).fee j) :=
  hl.toFinset.sum (fun i => (m i).fee) (fun u j hj _ => h.fee u j hj)

theorem score (h : SearchData Γ m p) (hl : Fast Γ l) :
    Fast Γ (fun i => Search.score (m i) (l i)) := by
  unfold Search.score
  refine Fast.qadd (h.pool.sum _ ?_) (h.charges hl)
  intro Δ u w hw _
  have support := (h.via u).users (hl.via u) hw
  exact (h.price u w hw).qmul (support.card.harmonic support.cardBound)

theorem paid (h : SearchData Γ m p) (hl : Fast Γ l) :
    Fast Γ (fun i => Search.paid (m i) (l i)) := by
  unfold Search.paid
  refine Fast.qadd (h.pool.sum _ ?_) (h.charges hl)
  intro Δ u w hw _
  have support := (h.via u).users (hl.via u) hw
  exact Fast.ite support.nonempty (h.price u w hw) (Fast.const (0 : ℚ))

theorem step [∀ i, DecidableEq (V i)] (h : SearchData Γ m p) (hl : Fast Γ l) :
    Fast Γ (fun i => Search.step (m i) (l i)) :=
  (h.proposals hl).choose hl (fun i => Search.score (m i))
    (fun u _ hx _ => (h.via u).score hx)

end KSum.BT.SearchData

/-!
# Space for the current and incumbent registers

Neither the seed nor any supplied block is assumed to be valid. A
current list is either still the original seed (possibly with repeated
IDs), or it is a deduplicated installation. Every live ID is drawn from
the fixed union of the seed and the menu. These two facts also bound
the second, best-so-far register.
-/

namespace KSum.BT
open KSum.Balanced

theorem size_nodup {A : Type} [Enc A] [DecidableEq A] {s : List A} (h : s.Nodup) :
    size s.toFinset = size s := by
  rw [size_finset, List.sum_toFinset _ h, size_list_eq]

namespace SearchSpace

variable {V E W : Type} [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (m : Search.Data V E W) (seed : List E)

/-- Only the unchanged seed can retain duplicates. -/
theorem source (j : ℕ) :
    let l := (Search.loop m seed j).1
    (l = seed ∨ l.Nodup) ∧ l.toFinset ⊆ Search.available m seed := by
  induction j with
  | zero => exact ⟨Or.inl rfl, Finset.subset_union_left⟩
  | succ j ih =>
    dsimp only
    rw [Search.current_succ]
    constructor
    · rcases Search.step_cases m (Search.loop m seed j).1 with eq | prop
      · rw [eq]
        exact ih.1
      · have hr := ((Search.mem_proposals m).mp prop).1
        obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp hr
        obtain ⟨_, _, he⟩ := List.mem_map.mp hm
        rw [← he]
        exact Or.inr (List.nodup_dedup _)
    · intro i hi
      rcases Search.step_subset m (List.mem_toFinset.mp hi) with old | add
      · exact ih.2 (List.mem_toFinset.mpr old)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatten.mpr add))

variable [Enc E]

theorem current (j : ℕ) : size (Search.loop m seed j).1 ≤
    size seed + size (Search.available m seed) := by
  obtain ⟨same | nd, sub⟩ := source m seed j
  · rw [same]
    exact Nat.le_add_right _ _
  · rw [← size_nodup nd]
    exact (size_subset sub).trans (Nat.le_add_left _ _)

theorem registers (j : ℕ) :
    size (Search.loop m seed j) ≤ 2 + 2 * (size seed + size (Search.available m seed)) := by
  obtain ⟨i, _, hi⟩ := Search.incumbent_mem m seed j
  change 2 + size (Search.loop m seed j).1 + size (Search.loop m seed j).2 ≤ _
  rw [hi]
  have hi' := current m seed i
  have hj := current m seed j
  omega

end SearchSpace

namespace SearchData
variable {Γ : Scope} {V E W : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, Enc (W i)]
    {m : ∀ i, Search.Data (V i) (E i) (W i)} {p : ℕ} {seed : ∀ i, List (E i)}
    [∀ i, DecidableEq (E i)] {n h : Γ.I → ℕ}

theorem available (d : SearchData Γ m p) (hs : Fast Γ seed) :
    Fast Γ (fun i => Search.available (m i) (seed i)) :=
  hs.toFinset.union d.menu.flatten.toFinset

variable [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)]

theorem loop (d : SearchData Γ m p) (hs : Fast Γ seed) (hn : Fast Γ n) (sn : Small Γ n) :
    Fast Γ (fun i => Search.loop (m i) (seed i) (n i)) := by
  let state := fun i => Search.loop (m i) (seed i)
  have cap : Fast.IterBound Γ n state :=
    ⟨_, (Poly.const 2).add ((hs.space.add (d.available hs).space).scale 2),
      fun i j _ => SearchSpace.registers (m i) (seed i) j⟩
  refine hn.iter sn state (hs.pair hs) cap ?_
  intro Δ u j _ _ prev
  have step := d.via u
  have next := step.step prev.fst
  have test := (step.paid next).qlt (step.paid prev.snd)
  exact next.pair (Fast.ite test next prev.snd)

theorem run (d : SearchData Γ m p) (hs : Fast Γ seed) (hh : Fast Γ h) (sh : Small Γ h)
    (hn : Fast Γ n) (sn : Small Γ n) :
    Fast Γ (fun i => Search.run (m i) (seed i) (h i) (n i)) :=
  (d.loop hs (hh.nmul hn) (sh.mul sn)).snd

end SearchData
end KSum.BT

/-! Compiling the tagged copy trick. The tag domain is an actual list
of n+1 IDs. Its size is charged along with the expanded menu. -/

namespace KSum.BT.SearchData
open KSum.Balanced

variable {Γ : Scope} {V E W : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, Enc (W i)]
    {m : ∀ i, Search.Data (V i) (E i) (W i)} {p : ℕ} {seed : ∀ i, List (E i)}
    [∀ i, DecidableEq (E i)] {n h : Γ.I → ℕ}

theorem copies (d : SearchData Γ m p) (hn : Fast Γ n) (sn : Small Γ n) :
    SearchData Γ (fun i => Search.copies (m i) (n i)) p := by
  have f := hn.nadd (Fast.const 1)
  have s := sn.plus 1
  refine ⟨GraphData.zero _ (fun u _ hx => d.graph.ends u _ hx.fst), d.target,
    d.redSet.setProduct (f.domFin s), d.arity, ?_, d.pool,
    fun u w hw => d.price u w hw, fun u _ hx => d.paths u _ hx.fst,
    fun u _ hx => d.fee u _ hx.fst⟩
  apply (f.finRange s).flatMap
  intro Δ u tag ht _
  apply (d.menu.via u).map
  intro Θ v block hb _
  apply hb.map
  intro Ξ w x hx _
  exact hx.pair (ht.via (v.comp w))

theorem runCopied [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)]
    (d : SearchData Γ m p) (hs : Fast Γ seed) (hh : Fast Γ h) (sh : Small Γ h)
    (hn : Fast Γ n) (sn : Small Γ n) :
    Fast Γ (fun i => Search.runCopied (m i) (seed i) (h i) (n i)) := by
  have z : Fast Γ (fun i => (0 : Fin (n i + 1))) := Fast.fin (Fast.const 0)
  have start := hs.map (fun i => Search.tag (0 : Fin (n i + 1)))
    (fun u _ hx _ => hx.pair (z.via u))
  exact ((d.copies hn sn).run start hh sh hn sn).map (fun _ => Prod.fst)
    (fun _ _ hpair _ => hpair.fst)

end KSum.BT.SearchData

/-!
# The actual decoded search branch on facility atoms

The same edge and fee access programs serve all witness records and
all copies. No finiteness instance for the space of paths is needed.
The seed and the menu may be arbitrary lists; semantic assumptions
such as connectivity and nonnegative costs are unnecessary for time.
-/

namespace KSum.BT
open KSum.Balanced Facility

variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    {c : ∀ i, E i → ℚ} {φ : ∀ i, V i → ℚ} {es : ∀ i, List (E i)} {js : ∀ i, List (V i)}
    {fs : ∀ i, List (Atom (V i) (E i))} {blocks : ∀ i, List (List (Atom (V i) (E i)))}

theorem SearchData.facility (hes : Fast Γ es) (hjs : Fast Γ js)
    (hc : FeeData Γ c) (hφ : FeeData Γ φ) (p : ℕ)
    (hs : Fast Γ fs) (hm : Fast Γ blocks) :
    SearchData Γ (fun i => Facility.searchData (es i) (js i) (c i) (φ i) p (fs i) (blocks i))
      p := by
  have reds := (hs.append hm.flatten).toFinset.setFilterBool (fun _ => Facility.color)
    (fun _ _ hx _ => hx.color)
  refine ⟨GraphData.zero _ (fun _ _ ha => ha.ends), hjs.toFinset.ground, reds, fun _ => rfl,
    hm, hes.toFinset, fun u w hw => hc u w hw, fun _ _ ha => ha.support, ?_⟩
  intro Δ u a ha
  exact ha.opening (φ := fun i => φ (u i)) (fun v x hx => hφ (u.comp v) x hx)

/-- A uniform program for the entire search including tags, exactly
h times the number of distinct customers many updates, and recovery of
the physical edge and site lists. The block bound p is fixed. -/
theorem Fast.facilityBranchAt (hes : Fast Γ es) (hjs : Fast Γ js)
    (hc : FeeData Γ c) (hφ : FeeData Γ φ) (p : ℕ)
    {h : Γ.I → ℕ} (hh : Fast Γ h) (sh : Small Γ h)
    (hs : Fast Γ fs) (hm : Fast Γ blocks) :
    Fast Γ (fun i => Facility.branch (es i) (js i) (c i) (φ i) p (h i) (fs i) (blocks i)) :=
  ((SearchData.facility hes hjs hc hφ p hs hm).runCopied hs hh sh
    hjs.toFinset.card hjs.toFinset.cardBound).facilityDecode

theorem Fast.facilityBranch (hes : Fast Γ es) (hjs : Fast Γ js)
    (hc : FeeData Γ c) (hφ : FeeData Γ φ) (p h : ℕ)
    (hs : Fast Γ fs) (hm : Fast Γ blocks) :
    Fast Γ (fun i => Facility.branch (es i) (js i) (c i) (φ i) p h (fs i) (blocks i)) :=
  Fast.facilityBranchAt hes hjs hc hφ p (Fast.const h) (Poly.const h) hs hm

end KSum.BT

/-!
# All branches and final physical selection

The fixed height controls the construction of the menu and the exchange
limit. The budget is read at run time. There is no feasibility, sign,
connectivity, cardinality or uniqueness condition in the compilation.
-/
namespace KSum.BT.GraphData
open Facility

variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ} {φ : ∀ i, V i → ℚ}
    {es : ∀ i, List (E i)} {vs js ws : ∀ i, List (V i)} {k a b : Γ.I → ℕ}

theorem trials (g : GraphData Γ G c)
    (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (de : Fast Γ (fun i => (Finset.univ : Finset (E i))))
    (hφ : FeeData Γ φ) (he : Fast Γ es) (hv : Fast Γ vs)
    (hj : Fast Γ js) (hw : Fast Γ ws) (hk : Fast Γ k) (h : ℕ) :
    Fast Γ (fun i => Facility.trials (G i) (es i) (c i) (φ i)
      (vs i) (js i) (ws i) (k i) h) := by
  have hs := g.starts hφ he hj hw hk
  have hm := g.menu dv de he hv hj hw h
  simp only [Facility.trials_eq]
  apply hs.map
  intro Δ u fs hf _
  exact Fast.facilityBranch (he.via u) (hj.via u) (c := fun i => c (u i))
    (φ := fun i => φ (u i)) (fun v e hz => g.price (u.comp v) e hz)
    (fun v f hz => hφ (u.comp v) f hz) (2^h) h hf (hm.via u)

theorem solveAt (g : GraphData Γ G c)
    (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (de : Fast Γ (fun i => (Finset.univ : Finset (E i))))
    (hφ : FeeData Γ φ) (he : Fast Γ es) (hv : Fast Γ vs)
    (hj : Fast Γ js) (hw : Fast Γ ws) (hk : Fast Γ k) (h : ℕ) :
    Fast Γ (fun i => Facility.solveAt (G i) (es i) (c i) (φ i)
      (vs i) (js i) (ws i) (k i) h) := by
  have ht := g.trials dv de hφ he hv hj hw hk h
  have blank := ((Fast.nil (A := E)).pair (Fast.nil (A := V))).some
  exact Fast.ite (hj.toFinset.eq Fast.emptySet) blank
    (ht.facilitySelect (c := c) (φ := φ) g.price hφ)

theorem solve (g : GraphData Γ G c)
    (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (de : Fast Γ (fun i => (Finset.univ : Finset (E i))))
    (hφ : FeeData Γ φ) (he : Fast Γ es) (hv : Fast Γ vs)
    (hj : Fast Γ js) (hw : Fast Γ ws) (hk : Fast Γ k) (h : ℕ)
    (hh : ∀ i, horizon (a i) (b i) = h) :
    Fast Γ (fun i => Facility.solve (G i) (es i) (c i) (φ i)
      (vs i) (js i) (ws i) (k i) (a i) (b i)) := by
  apply (g.solveAt dv de (φ := fun i => feesOn (ws i) (φ i))
    (fun u v hz => Fast.ite ((hw.via u).mem hz) (hφ u v hz) (Fast.const 0))
    he hv hj hw hk h).congr
  intro i
  rw [Facility.solve,hh i]

end KSum.BT.GraphData

/-!
# One binary program at a fixed search height

The height-indexed implementation reads all input fields from the raw
word. It also computes the height-one algorithm on nonempty inputs. The
approximation theorem later chooses the required height from the requested
accuracy. Only this latter choice uses the accuracy restriction.
-/

namespace KSum.Facility.Tape

def evaluateAt (h : ℕ) (g : Instance) :=
  Facility.solveAt (network g) (edges g) (price g) (feesOn (sites g) (fee g))
    (vertices g) (customers g) (sites g) (budget g) h

def wordAt (h : ℕ) (g : Instance) : Wire.Tape :=
  BT.Words.framed answerCodec ((evaluateAt h g).map (serialize g))

theorem wordAt_machine {h : ℕ} {g : Instance} (hw : wellFormed g)
    (hh : horizon (epsNum g) (epsDen g) = h) :
    wordAt h g = machine (input.put g) := by
  subst h
  exact BT.Words.f_word g hw

end KSum.Facility.Tape

namespace KSum.BT.Words
open Facility.Tape
variable {Γ : Scope} {g : Γ.I → Instance}

theorem fEvaluateAt (s : FFields Γ g) (h : ℕ) :
    Fast Γ (fun i => evaluateAt h (g i)) := by
  have dv := s.vertices.domain (fun i => vertex_complete (g i))
  have de := s.edges.domain (fun i => edge_complete (g i))
  exact s.graph.solveAt dv de (φ := fun i => Facility.feesOn (sites (g i)) (fee (g i)))
    (fun u _ hv => s.siteFees u hv) s.edges s.vertices s.customers s.sites s.budget h

theorem fAtHeight (s : Fast Γ (fun i => input.put (g i))) (h : ℕ) :
    Fast Γ (fun i => wordAt h (g i)) := by
  have hz := fEvaluateAt (fFields s) h
  exact write_option (fAnswer Γ) (hz.optionMap (fun i => serialize (g i))
    (fun _ _ hp _ => (vals hp.fst).pair (vals hp.snd)))

theorem fMachine (s : Fast Γ (fun i => input.put (g i))) (h : ℕ)
    (hw : ∀ i, wellFormed (g i)) (hh : ∀ i, horizon (epsNum (g i)) (epsDen (g i)) = h) :
    Fast Γ (fun i => machine (input.put (g i))) :=
  (fAtHeight s h).congr (fun i => wordAt_machine (hw i) (hh i))

end KSum.BT.Words
