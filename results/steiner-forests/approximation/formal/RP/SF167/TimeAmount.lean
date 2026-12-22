import RP.SF167.TimeNextPrice
namespace Tempo
open R67 Finset QCode
namespace Chart
def covers (d : Chart) (m : Scale) (k : ℕ) (x : ℚ) :=
  m=.limbs → OnGrid d.den x ∧ |x| ≤ (k:ℚ)*2^d.bits

variable {d : Chart} {m : Scale} {a b : ℚ} {k n j : ℕ}

theorem accepts.one (h : d.accepts m a) : d.covers m 1 a := by
  intro he
  exact ⟨(h he).exact,by simpa using (h he).norm⟩
namespace covers

theorem zero (d : Chart) (m : Scale) (k : ℕ) : d.covers m k 0 :=
  fun _ => ⟨OnGrid.zero _,by simp⟩

theorem more (h : d.covers m k a) (he : k≤n) : d.covers m n a :=
  fun hd => ⟨(h hd).1,(h hd).2.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr he) (by positivity))⟩

theorem add (h : d.covers m k a) (g : d.covers m n b) :
    d.covers m (k+n) (a+b) := by
  intro ht
  refine ⟨(h ht).1.add (g ht).1,?_⟩
  rw [Nat.cast_add,add_mul]
  exact (abs_add_le ..).trans (add_le_add (h ht).2 (g ht).2)

theorem neg (h : d.covers m k a) : d.covers m k (-a) :=
  fun ht => ⟨(h ht).1.neg,by rw [abs_neg];exact (h ht).2⟩
theorem sub (h : d.covers m k a) (g : d.covers m n b) :
    d.covers m (k+n) (a-b) := by rw [sub_eq_add_neg];exact h.add g.neg

theorem min (h : d.covers m k a) (g : d.covers m k b) :
    d.covers m k (Min.min a b) := by rw [min_def];split <;> assumption

theorem total {X : Type} (S : Finset X) (f : X → ℚ)
    (h : ∀ x ∈ S,d.covers m k (f x)) :
    d.covers m (S.card*k) (∑ x ∈ S,f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];apply zero
  | insert x S hx ih =>
    rw [sum_insert hx,card_insert_of_notMem hx,Nat.succ_mul,Nat.add_comm]
    exact (h _ (mem_insert_self ..)).add (ih fun _ he => h _ (mem_insert_of_mem he))

theorem sumList {X : Type} (l : List X) (f : X → ℚ)
    (h : ∀ x ∈ l,d.covers m k (f x)) :
    d.covers m (l.length*k) (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil];apply zero
  | cons a t ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul t.length,add_comm (t.length*k)]
    exact (h a List.mem_cons_self).add
      (ih fun _ he => h _ (List.mem_cons_of_mem _ he))

theorem exportTo (h : (d.grow j).covers m k a) (hjk : j+k≤n) :
    (d.grow n).accepts m a := by
  intro hx
  have hd : (d.grow j).den ∣ (d.grow n).den :=
    Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega : j≤n))
  refine ⟨(h hx).1.lift hd,(h hx).2.trans ?_⟩
  have ht : (k:ℚ)≤2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  calc
    _ ≤ 2^k * (2:ℚ)^(d.grow j).bits := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by simp only [grow];omega)

end covers
end Chart
end Tempo
