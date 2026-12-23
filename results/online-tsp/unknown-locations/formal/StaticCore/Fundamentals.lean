import Std
namespace OnlineRTSP
def digits (k : Nat) : Nat := k.log2 + 1
def mag (t : Rat) : Nat := digits t.num.natAbs
def ratBits (x : Rat) := 1 + mag x + digits x.den

def totalBits {α : Type} (w : α → Nat) : List α → Nat
 | [] => 0
 | a::as => w a + totalBits w as

theorem totalBits_dominates {α : Type} (w : α → Nat) {v : α} {l : List α}
    (h : v ∈ l) : w v ≤ totalBits w l := by
  induction l with
  | nil => contradiction
  | cons j js ih =>
    rw [totalBits]
    rcases List.mem_cons.mp h with e|h
    · subst v;omega
    · have := ih h;omega

theorem mag_bounded (t : Rat) : t.num.natAbs < 2^mag t := by
  by_cases h : t.num.natAbs = 0
  · simp [mag,digits,h]
  · exact (Nat.log2_lt h).mp (by unfold mag digits;omega)

theorem le_num_size (t : Rat) : t ≤ (t.num.natAbs : Rat) := by
  rw [Rat.le_iff]
  change t.num * 1 ≤ (t.num.natAbs : Int) * (t.den : Int)
  have z := t.den_nz
  have m := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ (t.den : Int) by omega)
              (show (0:Int) ≤ (t.num.natAbs : Int) by omega)
  omega

def cheapest {α : Type} (cost : α → Rat) (x : α) : List α → α
  | [] => x
  | y :: ys => cheapest cost (if cost x ≤ cost y then x else y) ys

theorem cheapest_mem {α : Type} (cost : α → Rat) (x : α) (xs : List α) :
    cheapest cost x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [cheapest]
  | cons y ys ih =>
    rw [cheapest]
    split <;> simp only [List.mem_cons] at * <;> grind

theorem cheapest_le {α : Type} (cost : α → Rat) (x : α) (xs : List α) {z : α}
    (h : z ∈ x :: xs) : cost (cheapest cost x xs) ≤ cost z := by
  induction xs generalizing x z with
  | nil => simp only [List.mem_singleton] at h;rw [h,cheapest];grind
  | cons y ys ih =>
    rw [cheapest]
    have all : ∀ v, cost (cheapest cost v ys) ≤ cost v :=
      fun v => ih v (List.mem_cons_self ..)
    split <;> simp only [List.mem_cons] at * <;> grind

def sumOn {α : Type} (xs : List α) (f : α → Rat) : Rat :=
  xs.foldr (fun a c => f a + c) 0

theorem sumOn_congr {α : Type} (xs : List α) {f g : α → Rat} (eq : ∀ a ∈ xs, f a = g a) :
    sumOn xs f = sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change f a + sumOn l f = g a + sumOn l g
    rw [eq a (List.mem_cons_self ..),ih (fun b h => eq b (.tail _ h))]

theorem sumOn_mono {α : Type} (xs : List α) {f g : α → Rat} (le : ∀ a ∈ xs, f a ≤ g a) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => unfold sumOn;grind
  | cons a l ih =>
    change f a + sumOn l f ≤ g a + sumOn l g
    have u := le a (List.mem_cons_self ..)
    have v := ih (fun b h => le b (.tail _ h))
    exact Rat.le_trans ((Rat.add_le_add_right).mpr u) ((Rat.add_le_add_left).mpr v)

theorem sumOn_constant {α : Type} (xs : List α) (x : Rat) :
    sumOn xs (fun _ => x) = (xs.length : Rat)*x := by
  induction xs with
  | nil => simp only [List.length_nil,sumOn,List.foldr_nil];grind
  | cons a l ih =>
    change x + sumOn l (fun _ => x) = _
    rw [ih,List.length_cons,Rat.natCast_add]
    grind
theorem sumOn_add {α} (l : List α) (f g : α → Rat) :
    sumOn l (fun i => f i + g i) = sumOn l f + sumOn l g := by
  induction l with
  | nil => simp [sumOn,Rat.add_zero]
  | cons x xs ih =>
    change f x + g x + sumOn xs (fun i => f i + g i) =
      f x + sumOn xs f + (g x + sumOn xs g)
    rw [ih];grind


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

def width (q : Rat) : Nat := max (digits q.num.natAbs) (digits q.den)

theorem digits_pos (n : Nat) : 0 < digits n := by unfold digits;omega

theorem fits (n : Nat) : n < 2^digits n := by
  by_cases h : n=0
  · subst n; exact Nat.pow_pos (by decide)
  · exact (Nat.log2_lt h).mp (by unfold digits;omega)

theorem digits_bound {n k : Nat} (h : n < 2^k) (hk : 0 < k) : digits n ≤ k := by
  by_cases e : n=0
  · subst n;change 1 ≤ k;exact hk
  · exact (Nat.log2_lt e).mpr h

theorem digits_mono {m n : Nat} (h : m ≤ n) : digits m ≤ digits n :=
  digits_bound (Nat.lt_of_le_of_lt h (fits _)) (digits_pos n)

theorem digits_pair (m n : Nat) : digits (m+n) ≤ max (digits m) (digits n) + 1 := by
  let k := max (digits m) (digits n)
  have a : m < 2^k := Nat.lt_of_lt_of_le (fits m) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
  have b : n < 2^k := Nat.lt_of_lt_of_le (fits n) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  apply digits_bound (k:=k+1) _ (by omega)
  rw [Nat.pow_succ];omega

theorem digits_prod (m n : Nat) : digits (m*n) ≤ digits m + digits n := by
  apply digits_bound _ (by have := digits_pos m;omega)
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (fits _) (fits _)

theorem width_bits (q : Rat) : width q ≤ ratBits q ∧ ratBits q ≤ 2*width q + 1 := by
  unfold width ratBits mag;omega

theorem width_pos (q : Rat) : 0 < width q :=
  Nat.lt_of_lt_of_le (digits_pos q.den) (Nat.le_max_right ..)

theorem width_quot (a b : Int) : width (Rat.divInt a b) ≤ max (digits a.natAbs) (digits b.natAbs) := by
  by_cases z : b=0
  · subst b
    rw [Rat.divInt_zero]
    change 1 ≤ max _ _
    exact Nat.le_trans (digits_pos a.natAbs) (Nat.le_max_left ..)
  have aux : ∀ v : Rat, Rat.divInt a b = v → width v ≤ max (digits a.natAbs) (digits b.natAbs) := by
    rintro ⟨u,d,p,q⟩ eq
    obtain ⟨k,nk,ea,eb⟩ := Rat.divInt_num_den z eq
    rw [ea,eb,Int.natAbs_mul,Int.natAbs_mul]
    have h := Int.natAbs_pos.mpr nk
    change max (digits u.natAbs) (digits d) ≤ max (digits (u.natAbs*k.natAbs)) (digits (d*k.natAbs))
    have a := digits_mono (Nat.le_mul_of_pos_right u.natAbs h)
    have b := digits_mono (Nat.le_mul_of_pos_right d h)
    omega
  exact aux _ rfl

theorem width_add (x y : Rat) : width (x+y) ≤ width x + width y + 1 := by
  have a : (x.den : Int) ≠ 0 := by have := x.den_nz;omega
  have b : (y.den : Int) ≠ 0 := by have := y.den_nz;omega
  have eq := Rat.divInt_add_divInt x.num y.num a b
  rw [Rat.num_divInt_den,Rat.num_divInt_den] at eq
  rw [eq]
  apply Nat.le_trans (width_quot _ _)
  apply Nat.max_le.mpr
  constructor
  · apply Nat.le_trans (digits_mono (Int.natAbs_add_le ..))
    rw [Int.natAbs_mul,Int.natAbs_mul]
    change digits (x.num.natAbs*y.den + y.num.natAbs*x.den) ≤ _
    have l := digits_pair (x.num.natAbs*y.den) (y.num.natAbs*x.den)
    have p := digits_prod x.num.natAbs y.den
    have q := digits_prod y.num.natAbs x.den
    unfold width;omega
  · rw [Int.natAbs_mul]
    change digits (x.den*y.den) ≤ _
    have := digits_prod x.den y.den
    unfold width;omega

theorem width_mul (x y : Rat) : width (x*y) ≤ width x + width y := by
  have eq := Rat.divInt_mul_divInt x.num y.num (d₁:=(x.den:Int)) (d₂:=(y.den:Int))
  rw [Rat.num_divInt_den,Rat.num_divInt_den] at eq
  rw [eq]
  apply Nat.le_trans (width_quot _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul]
  change max (digits (x.num.natAbs*y.num.natAbs)) (digits (x.den*y.den)) ≤ _
  have := digits_prod x.num.natAbs y.num.natAbs
  have := digits_prod x.den y.den
  unfold width;omega

@[simp] theorem width_neg (x : Rat) : width (-x) = width x := by
  simp [width]

theorem width_sub (x y : Rat) : width (x-y) ≤ width x + width y + 1 := by
  rw [Rat.sub_eq_add_neg]
  exact Nat.le_trans (width_add ..) (by rw [width_neg];omega)

theorem width_div (x y : Rat) : width (x/y) ≤ width x + width y := by
  rw [Rat.div_def]
  apply Nat.le_trans (width_mul ..)
  apply Nat.add_le_add_left
  rw [Rat.inv_def]
  apply Nat.le_trans (width_quot ..)
  change max (digits y.den) (digits y.num.natAbs) ≤ width y
  unfold width;omega

theorem width_max (a b : Rat) : width (max a b) ≤ max (width a) (width b) := by
  rw [Rat.max_def];split <;> omega

theorem width_min (a b : Rat) : width (min a b) ≤ max (width a) (width b) := by
  rw [Rat.min_def];split <;> omega

@[simp] theorem width_zero : width 0 = 1 := by decide +kernel
@[simp] theorem width_one : width 1 = 1 := by decide +kernel
@[simp] theorem width_two : width 2 = 2 := by decide +kernel

theorem flat_size (l : List α) (f : α → List β) (k : Nat)
    (sz : ∀ i, (f i).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,sz,ih,Nat.succ_mul]
    omega

theorem flat_ident {l : List α} {f g : α → List β}
    (sz : ∀ i, (f i).length = (g i).length) (e : l.flatMap f = l.flatMap g) :
    ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons] at e
    obtain ⟨a,b⟩ := List.append_inj e (sz x)
    intro i h
    rcases List.mem_cons.mp h with rfl|h
    · exact a
    · exact ih b i h

theorem totalBits_map (l : List α) (f : α → β) (w : β → Nat) :
    totalBits w (l.map f) = totalBits (fun i => w (f i)) l := by
  induction l with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,totalBits,ih]

theorem totalBits_append (x y : List α) (w : α → Nat) :
    totalBits w (x++y) = totalBits w x + totalBits w y := by
  induction x with
  | nil => simp [totalBits]
  | cons i x ih => simp only [List.cons_append,totalBits,ih,Nat.add_assoc]

theorem totalBits_upper {w : α → Nat} {l : List α} {k : Nat}
    (h : ∀ x ∈ l, w x ≤ k) : totalBits w l ≤ l.length * k := by
  induction l with
  | nil => simp [totalBits]
  | cons i v ih =>
    have a := h i (List.mem_cons_self ..)
    have b := ih (fun j m => h j (.tail _ m))
    rw [totalBits,List.length_cons,Nat.succ_mul]
    omega

end OnlineRTSP
