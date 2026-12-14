import Steiner.Language

/-!
# Sizes of exact signed rational values

Track twice the larger field length plus two. This measure is subadditive
under arithmetic, so summing many terms needs only one conversion back to
the full self-delimiting representation. No common scale is an input.
-/
namespace KSum.BT.BitSizes
open Bits WordOps

def peak (x : ℚ) := max (bitLength x.num.natAbs) (bitLength x.den)
def mass (x : ℚ) := 2 * (peak x + 1)

@[simp] theorem mass_zero : mass 0 = 4 := by decide
@[simp] theorem zero_size : size (0 : ℚ) = 9 := by decide
@[simp] theorem cast_size (n : ℕ) : size (n : ℚ) = size n + 4 := by
  simp only [size_rat,size_nat,ratSize,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast,
    show bitLength 1 = 1 from rfl]
  omega

theorem mass_le_size (x : ℚ) : mass x ≤ size x := by
  simp only [size_rat,ratSize,mass,peak]
  omega

theorem size_le_mass (x : ℚ) : size x ≤ 2 * mass x + 1 := by
  simp only [size_rat,ratSize,mass,peak]
  omega

private theorem peak_iff {x : ℚ} {k : ℕ} : peak x ≤ k ↔ Within x k := max_le_iff

private theorem within_peak (x : ℚ) : Within x (peak x) := peak_iff.mp le_rfl

private theorem digit_add {a b k : ℕ} (ha : bitLength a ≤ k) (hb : bitLength b ≤ k) :
    bitLength (a+b) ≤ k+1 := by
  by_cases h : a+b = 0
  · simp [h,bitLength]
  have h₁ := (lt_pow_bitLength a).trans_le (Nat.pow_le_pow_right (by decide) ha)
  have h₂ := (lt_pow_bitLength b).trans_le (Nat.pow_le_pow_right (by decide) hb)
  exact (Nat.log2_lt h).mpr (by rw [pow_succ]; omega)

theorem mass_add (x y : ℚ) : mass (x+y) ≤ mass x + mass y := by
  obtain ⟨hx,hxd⟩ := within_peak x
  obtain ⟨hy,hyd⟩ := within_peak y
  have h₁ : bitLength (x.num * (y.den : ℤ)).natAbs ≤ peak x + peak y := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (bitLength_mul_le _ _).trans (Nat.add_le_add hx hyd)
  have h₂ : bitLength (y.num * (x.den : ℤ)).natAbs ≤ peak x + peak y := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,add_comm (peak x)]
    exact (bitLength_mul_le _ _).trans (Nat.add_le_add hy hxd)
  have h₃ : peak (x+y) ≤ peak x + peak y + 1 := by
    rw [peak_iff,Within,Rat.num_add,Rat.den_add]
    exact ⟨(bitLength_mono (Int.natAbs_ediv_le_natAbs _ _)).trans
      ((bitLength_mono (Int.natAbs_add_le _ _)).trans (digit_add h₁ h₂)),
      (bitLength_mono (Nat.div_le_self _ _)).trans
        (Nat.le_succ_of_le ((bitLength_mul_le _ _).trans (Nat.add_le_add hxd hyd)))⟩
  unfold mass
  omega

theorem mass_mul (x y : ℚ) : mass (x*y) ≤ mass x + mass y := by
  obtain ⟨hx,hxd⟩ := within_peak x
  obtain ⟨hy,hyd⟩ := within_peak y
  have h : peak (x*y) ≤ peak x + peak y := by
    rw [peak_iff,Within,Rat.num_mul,Rat.den_mul]
    refine ⟨(bitLength_mono (Int.natAbs_ediv_le_natAbs _ _)).trans ?_,
      (bitLength_mono (Nat.div_le_self _ _)).trans
        ((bitLength_mul_le _ _).trans (Nat.add_le_add hxd hyd))⟩
    rw [Int.natAbs_mul]
    exact (bitLength_mul_le _ _).trans (Nat.add_le_add hx hy)
  unfold mass
  omega

@[simp] theorem mass_neg (x : ℚ) : mass (-x) = mass x := by
  simp only [mass,peak,Rat.neg_num,Rat.neg_den,Int.natAbs_neg]

theorem mass_inv (x : ℚ) : mass x⁻¹ ≤ mass x := by
  have := peak_iff.mpr (Widths.scalar_inv (within_peak x))
  unfold mass
  omega

theorem mass_sub (x y : ℚ) : mass (x-y) ≤ mass x + mass y := by
  rw [sub_eq_add_neg]
  exact (mass_add x (-y)).trans_eq (by rw [mass_neg])

theorem mass_div (x y : ℚ) : mass (x/y) ≤ mass x + mass y := by
  rw [div_eq_mul_inv]
  exact (mass_mul x y⁻¹).trans (Nat.add_le_add_left (mass_inv y) _)

@[simp] theorem neg_size (x : ℚ) : size (-x) = size x := by
  simp only [size_rat,ratSize,Rat.neg_num,Rat.neg_den,Int.natAbs_neg]

private theorem scalar_size {x y z : ℚ} (h : mass z ≤ mass x + mass y) :
    size z ≤ 2 * (size x + size y) + 1 := by
  have hz := size_le_mass z
  have hx := mass_le_size x
  have hy := mass_le_size y
  omega

theorem add_size (x y : ℚ) : size (x+y) ≤ 2 * (size x + size y) + 1 :=
  scalar_size (mass_add x y)

theorem sub_size (x y : ℚ) : size (x-y) ≤ 2 * (size x + size y) + 1 :=
  scalar_size (mass_sub x y)

theorem mul_size (x y : ℚ) : size (x*y) ≤ 2 * (size x + size y) + 1 :=
  scalar_size (mass_mul x y)

theorem div_size (x y : ℚ) : size (x/y) ≤ 2 * (size x + size y) + 1 :=
  scalar_size (mass_div x y)

end KSum.BT.BitSizes

/-! Summation bounds apply to arbitrary signs, repeated entries, lists of
occurrences, partial lists and unordered finite supports. -/
namespace KSum.BT.BitSizes
variable {α : Type} {B m n : ℕ} {f : α → ℚ} {xs ys : List α} {s t : Finset α}

def sumBound (n B : ℕ) := 9 + 2 * (n * B)

theorem sumBound_mono (hm : m ≤ n) : sumBound m B ≤ sumBound n B :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)) _

theorem sumBound_product (n B : ℕ) : sumBound n B ≤ 9 * (n+1) * (B+1) := by
  unfold sumBound
  nlinarith only [Nat.zero_le n,Nat.zero_le B,Nat.zero_le (n*B)]

theorem sumBound_poly {I : Type} {b n B : I → ℕ} (hn : Poly b n) (hb : Poly b B) :
    Poly b (fun i => sumBound (n i) (B i)) :=
  (Poly.const _).add ((hn.mul hb).scale _)

theorem mass_sum_map (xs : List α) (f : α → ℚ) :
    mass (xs.map f).sum ≤ 4 + (xs.map fun i => mass (f i)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := mass_add (f a) (xs.map f).sum
    simp only [List.map_cons,List.sum_cons]
    omega

theorem mass_list_bound (h : ∀ i ∈ xs, size (f i) ≤ B) :
    mass (xs.map f).sum ≤ 4 + xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := (mass_le_size (f a)).trans (h a List.mem_cons_self)
    have hs := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have hm := mass_add (f a) (xs.map f).sum
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem sum_map (h : ∀ i ∈ xs, size (f i) ≤ B) :
    size (xs.map f).sum ≤ sumBound xs.length B := by
  have h1 := mass_list_bound h
  have h2 := size_le_mass (xs.map f).sum
  unfold sumBound
  omega

theorem sum_list {l : List ℚ} (h : ∀ x ∈ l, size x ≤ B) :
    size l.sum ≤ sumBound l.length B := by
  simpa using sum_map (f := id) h

theorem sum_sublist (hs : ys.Sublist xs) (h : ∀ i ∈ xs, size (f i) ≤ B) :
    size (ys.map f).sum ≤ sumBound xs.length B :=
  (sum_map (f := f) (fun i hi => h i (hs.subset hi))).trans (sumBound_mono hs.length_le)

/-- A list of selected entries can contain repeated IDs. Its own length
is used in the bound. -/
theorem sum_selected (hs : ys ⊆ xs) (hm : ys.length ≤ m) (h : ∀ i ∈ xs, size (f i) ≤ B) :
    size (ys.map f).sum ≤ sumBound m B :=
  (sum_map (f := f) (fun i hi => h i (hs hi))).trans (sumBound_mono hm)

theorem mass_finset_bound (h : ∀ i ∈ s, size (f i) ≤ B) :
    mass (∑ i ∈ s, f i) ≤ 4 + s.card * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hhead := (mass_le_size (f a)).trans (h a (Finset.mem_insert_self ..))
    have htail := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hm := mass_add (f a) (∑ i ∈ s, f i)
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul]
    omega

theorem sum_finset (h : ∀ i ∈ s, size (f i) ≤ B) :
    size (∑ i ∈ s, f i) ≤ sumBound s.card B := by
  have h1 := mass_finset_bound h
  have h2 := size_le_mass (∑ i ∈ s, f i)
  unfold sumBound
  omega

theorem sum_subset (hs : t ⊆ s) (h : ∀ i ∈ s, size (f i) ≤ B) :
    size (∑ i ∈ t, f i) ≤ sumBound s.card B :=
  (sum_finset (f := f) (fun i hi => h i (hs hi))).trans
    (sumBound_mono (Finset.card_le_card hs))

theorem sum_subset_list [DecidableEq α] (hs : t ⊆ xs.toFinset) (h : ∀ i ∈ xs, size (f i) ≤ B) :
    size (∑ i ∈ t, f i) ≤ sumBound xs.length B :=
  (sum_subset (f := f) hs (fun i hi => h i (List.mem_toFinset.mp hi))).trans
    (sumBound_mono (List.toFinset_card_le xs))

end KSum.BT.BitSizes

/-! Bounds on all route offers, including nonwinning entries and walks
with repeated IDs. They do not require nonnegativity for the size argument. -/
namespace KSum.BT.BitSizes

variable {V E : Type} [DecidableEq V] {G : Network V E} {es : List E}
    {c : E → ℚ} {x v : V} {i B : ℕ} {q : Distance.Quote E}

theorem distance_table (hc : ∀ e ∈ es, size (c e) ≤ B)
    (h : (v,q) ∈ Distance.table G es c x i) :
    size q.1 ≤ sumBound i B ∧ q.2.length ≤ i := by
  obtain ⟨_,hs,hl,he⟩ := Distance.table_spec h
  exact ⟨he ▸ sum_selected hs hl hc,hl⟩

theorem distance_quote [Enc E] {A : ℕ}
    (he : ∀ e ∈ es, size e ≤ A) (hc : ∀ e ∈ es, size (c e) ≤ B)
    (h : (v,q) ∈ Distance.table G es c x i) :
    size q ≤ 2 + sumBound i B + (i * (2 + A) + 2) := by
  obtain ⟨_,hs,hl,_⟩ := Distance.table_spec h
  have hq := (distance_table hc h).1
  have hp := size_list q.2 A (fun e h => he e (hs h))
  have hlen := Nat.mul_le_mul_right (2+A) hl
  change 2 + size q.1 + size q.2 ≤ _
  omega

theorem shortest_mass (hc : ∀ e ∈ es, size (c e) ≤ B)
    (h : Distance.shortest G es c x v = some q) :
    mass q.1 ≤ 4 + es.length * B ∧ q.2.length ≤ es.length := by
  obtain ⟨_,hs,hl,he⟩ := Distance.shortest_walk h
  have hm := mass_list_bound (xs := q.2) (f := c) (fun e h => hc e (hs h))
  have hmul := Nat.mul_le_mul_right B hl
  rw [he]
  exact ⟨by omega,hl⟩

theorem shortest_price (hc : ∀ e ∈ es, size (c e) ≤ B)
    (h : Distance.shortest G es c x v = some q) :
    size q.1 ≤ sumBound es.length B ∧ q.2.length ≤ es.length := by
  obtain ⟨_,hs,hl,he⟩ := Distance.shortest_walk h
  exact ⟨he ▸ sum_selected hs hl hc,hl⟩

theorem distance_mass {d : ℚ} (hc : ∀ e ∈ es, size (c e) ≤ B)
    (h : Distance.distance G es c x v = some d) :
    mass d ≤ 4 + es.length * B := by
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (shortest_mass hc hq).1

theorem distance_price {d : ℚ} (hc : ∀ e ∈ es, size (c e) ≤ B)
    (h : Distance.distance G es c x v = some d) :
    size d ≤ sumBound es.length B := by
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (shortest_price hc hq).1

end KSum.BT.BitSizes

/-!
# Bit sizes in the colored tree table

An attachment is one finite distance. Including two additional distances
in the induction bound makes the join recurrence additive. All rows and
candidate offers obey the bound, irrespective of their rank among ties.
-/
namespace KSum.BT.BitSizes
variable {V E : Type} {C : Type*}
    {D : V → V → Option ℚ} {vs ts : List V} {code : V → C} {x : V}
    {P L N M : ℕ} {l r : List (Table.Row V)} {u q : Table.Row V}

theorem offer_mass (hd : ∀ x y d, D x y = some d → mass d ≤ L)
    (hu : mass u.1 + 2*L ≤ N) (h : Table.offer D x u = some q) :
    mass q.1 + L ≤ N := by
  obtain ⟨d,he,rfl⟩ := Option.map_eq_some_iff.mp h
  have h₁ := hd _ _ _ he
  have h₂ := mass_add u.1 d
  change mass (u.1+d) + L ≤ N
  omega

theorem best_mass (hd : ∀ x y d, D x y = some d → mass d ≤ L)
    (hl : ∀ u ∈ l, mass u.1 + 2*L ≤ N) (h : Table.best D x l = some q) :
    mass q.1 + L ≤ N := by
  have hm : q ∈ l.filterMap (Table.offer D x) := List.argmin_mem h
  obtain ⟨u,hu,he⟩ := List.mem_filterMap.mp hm
  exact offer_mass hd (hl _ hu) he

theorem combine_mass (hd : ∀ x y d, D x y = some d → mass d ≤ L)
    (hl : ∀ u ∈ l, mass u.1 + 2*L ≤ N) (hr : ∀ v ∈ r, mass v.1 + 2*L ≤ M)
    (h : Table.combine D l r x = some q) : mass q.1 + 2*L ≤ N + M := by
  cases h₁ : Table.best D x l with
  | none => simp [Table.combine,h₁] at h
  | some a =>
    cases h₂ : Table.best D x r with
    | none => simp [Table.combine,h₁,h₂] at h
    | some b =>
      simp only [Table.combine,h₁,h₂,Option.some.injEq] at h
      subst q
      have ha := best_mass hd hl h₁
      have hb := best_mass hd hr h₂
      have hc := mass_add a.1 b.1
      change mass (a.1 + b.1) + 2*L ≤ N + M
      omega

variable [DecidableEq C] {p a b : Table.Pattern C} {h : ℕ}

theorem solve_mass (hd : ∀ x y d, D x y = some d → mass d ≤ L)
    (hp : q ∈ Table.solve D vs ts code p) :
    mass q.1 + 2*L ≤ 2^p.height * (4 + 2*L) := by
  induction p generalizing q with
  | leaf j =>
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
    simp [Table.Pattern.height]
  | join a b ha hb =>
    obtain ⟨v,_,he⟩ := List.mem_filterMap.mp hp
    have h₁ := combine_mass hd (fun u hu => ha hu) (fun w hw => hb hw) he
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left a.height b.height)
    have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right a.height b.height)
    rw [Table.Pattern.height,pow_succ,mul_two,add_mul]
    exact h₁.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h₂) (Nat.mul_le_mul_right _ h₃))

theorem solve_mass_height (hd : ∀ x y d, D x y = some d → mass d ≤ L)
    (hh : p.height ≤ h) (hp : q ∈ Table.solve D vs ts code p) :
    mass q.1 + 2*L ≤ 2^h * (4 + 2*L) :=
  (solve_mass hd hp).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hh))

/-- P is the leaf cap, normally 2^h. The other parameters are the
number of physical entries and the maximum size of a listed edge price. -/
def dpBound (P m B : ℕ) := 2 * (P * (4 + 2 * (4 + m*B))) + 1

theorem dpBound_poly {I : Type} {base P m B : I → ℕ} (hp : Poly base P)
    (hm : Poly base m) (hb : Poly base B) :
    Poly base (fun i => dpBound (P i) (m i) (B i)) :=
  ((hp.mul ((Poly.const 4).add (((Poly.const 4).add (hm.mul hb)).scale 2))).scale 2).plus 1

variable [DecidableEq V] {G : Network V E} {es : List E} {c : E → ℚ} {B : ℕ}

private theorem from_mass {m B : ℕ} {q : ℚ}
    (hm : mass q ≤ P * (4 + 2 * (4 + m*B))) : size q ≤ dpBound P m B := by
  have hs := size_le_mass q
  unfold dpBound
  omega

theorem dp_row (hc : ∀ e ∈ es, size (c e) ≤ B) (hh : p.height ≤ h)
    (hq : q ∈ Table.solve (Distance.distance G es c) vs ts code p) :
    size q.1 ≤ dpBound (2^h) es.length B := by
  have hm := solve_mass_height (fun _ _ _ he => distance_mass hc he) hh hq
  exact from_mass ((Nat.le_add_right ..).trans hm)

theorem dp_offer (hc : ∀ e ∈ es, size (c e) ≤ B) (hh : p.height ≤ h)
    (hu : u ∈ Table.solve (Distance.distance G es c) vs ts code p)
    (hq : Table.offer (Distance.distance G es c) x u = some q) :
    size q.1 ≤ dpBound (2^h) es.length B := by
  have hd : ∀ x y d, Distance.distance G es c x y = some d → mass d ≤ 4 + es.length*B :=
    fun _ _ _ he => distance_mass hc he
  have hm := offer_mass hd (solve_mass_height hd hh hu) hq
  exact from_mass ((Nat.le_add_right ..).trans hm)

theorem dp_best (hc : ∀ e ∈ es, size (c e) ≤ B) (hh : p.height ≤ h)
    (hq : Table.best (Distance.distance G es c) x
      (Table.solve (Distance.distance G es c) vs ts code p) = some q) :
    size q.1 ≤ dpBound (2^h) es.length B := by
  have hm : q ∈ (Table.solve (Distance.distance G es c) vs ts code p).filterMap
      (Table.offer (Distance.distance G es c) x) := List.argmin_mem hq
  obtain ⟨u,hu,he⟩ := List.mem_filterMap.mp hm
  exact dp_offer hc hh hu he

theorem dp_combine (hc : ∀ e ∈ es, size (c e) ≤ B)
    (hh : (Table.Pattern.join a b).height ≤ h)
    (hq : Table.combine (Distance.distance G es c)
      (Table.solve (Distance.distance G es c) vs ts code a)
      (Table.solve (Distance.distance G es c) vs ts code b) x = some q) :
    size q.1 ≤ dpBound (2^h) es.length B := by
  have hd : ∀ x y d, Distance.distance G es c x y = some d → mass d ≤ 4 + es.length*B :=
    fun _ _ _ he => distance_mass hc he
  have hm := combine_mass hd (fun _ hu => solve_mass hd hu) (fun _ hv => solve_mass hd hv) hq
  apply from_mass
  apply (Nat.le_add_right ..).trans
  refine hm.trans ?_
  rw [← add_mul]
  apply Nat.mul_le_mul_right
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  rw [Table.Pattern.height,pow_succ,mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left ..))
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))

end KSum.BT.BitSizes
