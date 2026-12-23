import StaticCore.BitTables
import StaticCore.ScaleCapacity
namespace OnlineRTSP.Bit
open Stack
variable {A B I : Type} [Codec A] [Codec B] {n : I → Nat} {s : I → Expr}

omit [Codec B] in
theorem scalar_bound (f : B → A → B) (measure : B → Nat)
    (bill : ∀ b a, measure (f b a) ≤ measure b + width a + 1)
    (l : List A) (u : B) :
    measure (l.foldl f u) ≤ measure u+width l := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,width_cons]
    have := ih (f u a);have := bill u a;omega

theorem Ready.scalar {l : I → List A} (h : Ready n s l) (init : B) (f : B → A → B)
    (measure : B → Nat) (cap : ∀ b, width b ≤ 8*measure b+7)
    (bill : ∀ b a, measure (f b a) ≤ measure b + width a + 1)
    (go : ∀ {J : Type} {N : J → Nat} {z : J → Expr} {x : J → B} {y : J → A},
       Ready N z x → Ready N z y → Ready N z (fun j => f (x j) (y j))) :
    Ready n s (fun i => (l i).foldr (fun a b => f b a) init) := by
  have size : SmallSteps n (fun i => (l i).reverse) (fun _ => init) (fun _ => f) := by
    apply (((Bounded.const _ 8).times ((Bounded.const _ (measure init)).plus
      (h.rev.reindex AtStep.i).bound)).plus (Bounded.const _ 7)).le
    intro j
    simp only [AtStep.acc]
    apply Nat.le_trans (cap _)
    have e := scalar_bound f measure bill j.prev init
    have := j.prev_le;omega
  exact (h.rev.foldWith (h.const init) size (fun a old _ => go old a)).same
    (fun _ => List.foldl_reverse)

theorem nat_cap (n : Nat) : width n ≤ 8*digits n+7 := by have := width_nat n;omega
theorem Ready.natSum {l : I → List Nat} (h : Ready n s l) :
    Ready n s (fun i => (l i).foldr (fun x y => x+y) 0) :=
  h.scalar 0 (fun t x => x+t) OnlineRTSP.digits nat_cap (fun b a => by
    have := digits_pair a b;have := width_nat a;omega) (fun t x => x.add t)

theorem Ready.natProd {l : I → List Nat} (h : Ready n s l) :
    Ready n s (fun i => (l i).foldr (fun x y => x*y) 1) :=
  h.scalar 1 (fun t x => x*t) OnlineRTSP.digits nat_cap (fun b a => by
    have := digits_prod a b;have := width_nat a;omega) (fun t x => x.mul t)

theorem Ready.sum {l : I → List Rat} (h : Ready n s l) :
    Ready n s (fun i => (l i).foldr (fun x y => x+y) 0) :=
  h.scalar 0 (fun t x => x+t) OnlineRTSP.width (fun x => (rwidth x).2) (fun b a => by
    have := width_add a b;have := rwidth a;omega) (fun t x => x.ratAdd t)

theorem Ready.digitCount {x : I → Nat} (h : Ready n s x) :
    Unary n s (fun i => OnlineRTSP.digits (x i)) := by
  have v := h.significant.unary
  simp only [little_size] at v
  exact v

theorem pow_two_list (k : Nat) : unLittle (List.replicate k false ++ [true])=2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.cons_append,unLittle,ih,Nat.pow_succ];simp [Nat.mul_comm]

theorem Unary.powTwo {k : I → Nat} (h : Unary n s k) : Ready n s (fun i => 2^(k i)) :=
  ((h.copies (h.value.const false)).append (h.value.const [true])).unLittle.same
    (fun _ => pow_two_list _)

omit [Codec A] in
theorem total_eq (f : A → Nat) (l : List A) :
    (l.map f).foldr (fun x y => x+y) 0=totalBits f l := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.map_cons,List.foldr_cons,ih,totalBits]

omit [Codec A] in
theorem common_eq (f : A → Rat) (l : List A) :
    ((l.map f).map Rat.den).foldr (fun x y => x*y) 1=Flow.common f l := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.map_cons,List.map_cons,List.foldr_cons,ih,Flow.common]

variable {E : I → Type} [ce : ∀ i, Codec (E i)] {l : ∀ i, List (E i)}

theorem Calc.total (h : Calc n s l) {f : ∀ i, E i → Nat} (t : Apply n s f) :
    Ready n s (fun i => totalBits (f i) (l i)) :=
  (h.vector t).use.natSum.same (fun _ => total_eq ..)

theorem Calc.sumOn (h : Calc n s l) {f : ∀ i, E i → Rat} (t : Apply n s f) :
    Ready n s (fun i => OnlineRTSP.sumOn (l i) (f i)) :=
  (h.vector t).use.sum.same (fun i => by rw [List.foldr_map];rfl)

theorem Calc.common (h : Calc n s l) {f : ∀ i, E i → Rat} (t : Apply n s f) :
    Ready n s (fun i => Flow.common (f i) (l i)) :=
  ((h.vector t).use.mapWith (fun _ => Rat.den) (fun v _ => v.ratDen)).natProd.same
    (fun _ => common_eq ..)

theorem Calc.scaled (h : Calc n s l) {f : ∀ i, E i → Rat} (t : Apply n s f) :
    Apply n s (fun i => Flow.scaled (l i) (f i)) :=
  fun ⦃_ _⦄ p a ctx u =>
    (((h.common t).ofNat.pull p ctx).ratMul (t p a ctx u).use).floor.posPart.calc
end OnlineRTSP.Bit
