import Candidate.Serialization

/-! Four independent fields of a *single* finite seed. All proofs are
    identities of finite sums. No independence of customer times is used. -/
namespace OnlineRTSP
variable {α β : Type} {a b : Nat}

theorem sum_perm {xs ys : List α} (hp : xs.Perm ys) (f : α → Rat) :
    sumOn xs f = sumOn ys f := by
  induction hp with
  | nil => rfl
  | cons x h ih => exact congrArg (f x + ·) ih
  | swap x y xs =>
    change f y + (f x + sumOn xs f) = f x + (f y + sumOn xs f)
    grind
  | trans _ _ ih jh => exact ih.trans jh

theorem sum_append (l m : List α) (f : α → Rat) :
    sumOn (l++m) f = sumOn l f + sumOn m f := by
  induction l with
  | nil => exact (Rat.zero_add _).symm
  | cons x xs ih =>
    change f x + sumOn (xs ++ m) f = f x + sumOn xs f + _
    rw [ih,Rat.add_assoc]

theorem sum_map (xs : List α) (g : α → β) (f : β → Rat) :
    sumOn (xs.map g) f = sumOn xs (fun i => f (g i)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => exact congrArg (f (g a) + ·) ih

theorem sum_flat (xs : List α) (g : α → List β) (f : β → Rat) :
    sumOn (xs.flatMap g) f = sumOn xs (fun i => sumOn (g i) f) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons,sum_append,ih]
    rfl

theorem sum_scale (xs : List α) (f : α → Rat) (c : Rat) :
    sumOn xs (fun i => f i * c) = sumOn xs f * c := by
  induction xs with
  | nil => exact (Rat.zero_mul _).symm
  | cons a as ih =>
    change f a * c + sumOn as (fun i => f i * c) = (f a + sumOn as f) * c
    rw [ih,Rat.add_mul]

theorem nodup_map_injective {xs : List α} (h : xs.Nodup)
    (g : α → β) (inj : ∀ i j, g i = g j → i=j) : (xs.map g).Nodup := by
  apply List.pairwise_map.mpr
  exact h.imp (fun e q => e (inj _ _ q))

theorem nodup_flat {xs : List α} (h : xs.Nodup) (g : α → List β)
    (each : ∀ i, (g i).Nodup)
    (dis : ∀ i j u, u ∈ g i → u ∈ g j → i=j) :
    (xs.flatMap g).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i is ih =>
    obtain ⟨fresh,h'⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨each i,ih h',?_⟩
    intro u hu v hv e
    subst v
    obtain ⟨j,hj,hg⟩ := List.mem_flatMap.mp hv
    have := dis i j u hu hg
    grind

def joinSeed (x : Seed a) (y : Seed b) : Seed (a+b) :=
  unpackSeed (packSeed x ++ packSeed y) (by simp only [List.length_append,packSeed_size])

def firstSeed (x : Seed (a+b)) : Seed a :=
  unpackSeed ((packSeed x).take a) (List.length_take_of_le (by rw [packSeed_size];omega))

def lastSeed (x : Seed (a+b)) : Seed b :=
  unpackSeed ((packSeed x).drop a) (by rw [List.length_drop,packSeed_size];omega)

theorem pack_inj {k : Nat} (x y : Seed k) (h : packSeed x = packSeed y) : x=y := by
  have a := congrArg unLittle h
  exact Fin.ext ((little_correct _ k x.isLt).symm.trans (a.trans (little_correct _ k y.isLt)))

theorem split_join (x : Seed a) (y : Seed b) :
    firstSeed (joinSeed x y) = x ∧ lastSeed (joinSeed x y) = y := by
  constructor
  · apply pack_inj
    rw [firstSeed,pack_unpackSeed,joinSeed,pack_unpackSeed]
    simpa only [packSeed_size] using (List.take_left (l₁:=packSeed x) (l₂:=packSeed y))
  · apply pack_inj
    rw [lastSeed,pack_unpackSeed,joinSeed,pack_unpackSeed]
    simpa only [packSeed_size] using (List.drop_left (l₁:=packSeed x) (l₂:=packSeed y))

theorem join_split (x : Seed (a+b)) : joinSeed (firstSeed (a:=a) (b:=b) x) (lastSeed x) = x := by
  apply pack_inj
  rw [joinSeed,pack_unpackSeed,firstSeed,pack_unpackSeed,lastSeed,pack_unpackSeed,
      List.take_append_drop]

theorem seed_product (a b : Nat) :
    (List.finRange (2^(a+b))).Perm
      ((List.finRange (2^a)).flatMap fun x =>
        (List.finRange (2^b)).map (joinSeed (a:=a) (b:=b) x)) := by
  let g := fun x : Seed a => (List.finRange (2^b)).map (joinSeed (b:=b) x)
  have h : ∀ x : Seed a, (g x).Nodup := by
    intro x
    apply nodup_map_injective (List.nodup_finRange _) (joinSeed x)
    intro i j e
    rw [←(split_join x i).2,e,(split_join x j).2]
  have h' : ∀ i j w, w ∈ g i → w ∈ g j → i=j := by
    intro i j w k l
    obtain ⟨u,_,hu⟩ := List.mem_map.mp k
    obtain ⟨v,_,hv⟩ := List.mem_map.mp l
    exact (split_join i u).1.symm.trans
      ((congrArg (firstSeed (a:=a) (b:=b)) (hu.trans hv.symm)).trans (split_join j v).1)
  apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
    (nodup_flat (List.nodup_finRange _) g h h')).mpr
  intro w
  constructor
  · intro _
    exact List.mem_flatMap.mpr ⟨firstSeed w,List.mem_finRange _,List.mem_map.mpr
      ⟨lastSeed w,List.mem_finRange _,join_split _⟩⟩
  · exact fun _ => List.mem_finRange _

theorem mean_split (a b : Nat) (f : Seed (a+b) → Rat) :
    mean f = mean (k:=a) (fun i => mean (k:=b) (fun j => f (joinSeed i j))) := by
  unfold mean
  rw [sum_perm (seed_product a b),sum_flat]
  simp only [sum_map,Rat.div_def]
  rw [sum_scale]
  rw [show ((2^(a+b) : Nat) : Rat) = ((2^a : Nat) : Rat)*((2^b : Nat) : Rat)
        by rw [Nat.pow_add,Rat.natCast_mul]]
  rw [Rat.inv_mul_rev,Rat.mul_assoc]

def jointSeed (side : Seed 1) (position : Seed 55) (first : Seed 130) (last : Seed 70) :
    Seed 256 := joinSeed side (joinSeed position (joinSeed first last))

theorem four_fields (f : Seed 256 → Rat) :
    mean f = mean (k:=1) (fun side => mean (k:=55) (fun position =>
      mean (k:=130) (fun first => mean (k:=70) (fun last =>
        f (jointSeed side position first last))))) := by
  rw [mean_split 1 255 f]
  apply sum_congr_ext
  intro s
  rw [mean_split 55 200]
  apply sum_congr_ext
  intro pos
  rw [mean_split 130 70]
  rfl
where
  sum_congr_ext {m : Nat} {a b : Seed m → Rat} (h : ∀ i, a i = b i) :
      mean a = mean b := congrArg mean (funext h)

end OnlineRTSP
