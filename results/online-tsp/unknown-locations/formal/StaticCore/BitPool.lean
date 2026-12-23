import StaticCore.BitSum
namespace OnlineRTSP.Bit
open Stack Stored

def footprint (k b : Nat) := (k+b+2)*k+1

theorem footprint_mono {k b k' b' : Nat} (p : k ≤ k') (q : b ≤ b') :
    footprint k b ≤ footprint k' b' :=
  Nat.add_le_add (Nat.mul_le_mul (by omega : k+b+2 ≤ k'+b'+2) p) (Nat.le_refl _)

theorem saved_width {A B : Type} [Codec A] [Codec B] {l : List A} {f : A → B}
    {m k : Nat} (small : width l ≤ k) (cap : ∀ i ∈ l, width (f i) ≤ m) :
    width (save l f) ≤ footprint k m := by
  have one : ∀ x ∈ save l f, width x ≤ k+m+1 := by
    intro x p
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp p
    rw [width_pair];have := cap i e;have := width_mem e;omega
  have p := width_list one
  have h := width_length l
  rw [save_length] at p
  exact Nat.le_trans p (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_refl _))

theorem saved_at {A B : Type} [Codec A] [Codec B] {l : List A} {i : A}
    (f : A → B) (m : i ∈ l) : width (f i) ≤ width (save l f) := by
  have hit : (i,f i) ∈ save l f := List.mem_map.mpr ⟨_,m,rfl⟩
  have a := width_mem hit
  rw [width_pair] at a;omega

variable {I J : Type} {n : I → Nat} {s : I → Expr} {A B : I → Type}
    [ca : ∀ i, Codec (A i)] [cb : ∀ i, Codec (B i)]
    {l : ∀ i, List (A i)} {u v : I → Nat}

theorem foot (h : Bounded n u) (g : Bounded n v) :
    Bounded n (fun i => footprint (u i) (v i)) :=
  ((((h.plus g).plus (Bounded.const _ 2)).times h).plus (Bounded.const _ 1))

structure Pool (n : I → Nat) (s : I → Expr) (l : ∀ i, List (A i)) : Prop where
  data : Calc n s l
  full : ∀ i a, a ∈ l i

theorem Pool.pull (h : Pool n s l) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Pool (fun j => n (p j)) z (fun j => l (p j)) :=
  ⟨h.data.pull p ctx,fun _ => h.full _⟩

theorem Pool.bound (h : Pool n s l) : Bounded n (fun i => width (l i)) := h.data.bound

theorem Pool.unary (h : Pool n s l) : Unary n s (fun i => (l i).length) := h.data.asDisplay.num

theorem Pool.lookup [∀ i, DecidableEq (A i)] [∀ i, Faithful (A i)]
    (h : Pool n s l) {f : ∀ i, A i → B i} {a : ∀ i, B i}
    (table : Calc n s (fun i => save (l i) (f i))) (base : Calc n s a) : Apply n s f :=
  table.saved base h.full

theorem Pool.save [∀ i, DecidableEq (A i)] [∀ i, Faithful (A i)]
    (h : Pool n s l) {f : ∀ i, A i → B i} {a : ∀ i, B i}
    (base : Calc n s a) (t : Apply n s f) :
    Apply n s (fun i => Stored.lookup (a i) (Stored.save (l i) (f i))) :=
  (h.data.save t).table base

theorem Calc.finGet (h : Calc n s l) {x : ∀ i, Fin (l i).length} (v : Calc n s x) :
    Calc n s (fun i => (l i).get (x i)) := by
  have u : Ready n s (fun i => (x i).val) := v
  apply Calc.unwrap
  apply (h.index u).same
  intro i;rw [List.getElem?_eq_getElem (x i).isLt];rfl

theorem Calc.names (h : Calc n s l) : Pool n s (fun i => Flow.names (l i)) := by
  refine ⟨?_,fun _ _ => List.mem_finRange _⟩
  apply Display.calc
  exact (h.asDisplay.num.indices.transform (fun _ a => encode a) (fun t _ => t)).values

end OnlineRTSP.Bit
