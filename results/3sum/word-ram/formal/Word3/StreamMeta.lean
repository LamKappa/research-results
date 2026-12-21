import Word3.StreamPower
import Word3.Realize

/-!
A small compiler for the fixed collection of descriptor fields. Every
nonconstant address is computed from charged runtime powers. The emitter
uses registers 20 through 28 as compiler scratch and leaves all other
positions untouched except the explicitly assigned descriptor words.
-/

namespace Word3.Stream.Meta
open Word3.Ram Word3.Kron

inductive Key where
  | mainDepth | tailDepth | rank | freq | dataA | dataB
  | midA | midB | midC | dataC | tail

def Key.index : Key → ℕ
  | .mainDepth => 0
  | .tailDepth => 1
  | .rank => 10
  | .freq => 11
  | .dataA => 12
  | .dataB => 13
  | .midA => 14
  | .midB => 15
  | .midC => 16
  | .dataC => 17
  | .tail => 18

def powers (i j a b c o R d Y Z e : ℕ) : Key → ℕ
  | .mainDepth => d
  | .tailDepth => e
  | .rank => R^d
  | .freq => Z^e
  | .dataA => i^d
  | .dataB => j^d
  | .midA => a^d
  | .midB => b^d
  | .midC => c^d
  | .dataC => o^d
  | .tail => Y^e

def Available (m : Store) (u : Key → ℕ) := ∀ k : Key, m k.index = (u k : ℤ)
def Small (u : Key → ℕ) (B : ℕ) := ∀ k, u k ≤ B

inductive Field where
  | fixed
  | arg (t : Key)
  | second (t : Key)
  | third (t : Key)
  | start
  | next (q : Field) (x y : Key)

def Field.value (u : Key → ℕ) : Field → ℕ
  | .fixed => 97
  | .arg t => u t
  | .second t => 97+u t
  | .third t => 97+2*u t
  | .start => 97+3*max (u .rank) (u .freq)
  | .next q x y => q.value u + u x * u y

def big : Term :=
  .choose (.op .lt (.reg Key.rank.index) (.reg Key.freq.index))
    (.reg Key.rank.index) (.reg Key.freq.index)

def Field.term : Field → Term
  | .fixed => .constant 97
  | .arg t => .reg t.index
  | .second t => .op .add (.constant 97) (.reg t.index)
  | .third t => .op .add (.constant 97) (.op .mul (.constant 2) (.reg t.index))
  | .start => .op .add (.constant 97) (.op .mul (.constant 3) big)
  | .next q x y => .op .add q.term (.op .mul (.reg x.index) (.reg y.index))

def Field.weight : Field → ℕ
  | .next q _ _ => q.weight + 1
  | .fixed | .arg _ | .second _ | .third _ | .start => 1

theorem Key.low (k : Key) : k.index < 20 := by cases k <;> decide

theorem Field.short (q : Field) : q.term.height ≤ 9 := by
  induction q with
  | next q x y ih =>
    simp only [term,Term.height]
    omega
  | _ => simp [term,big,Term.height]

def scratch : Temp := ⟨20,29⟩

variable {D : Device} {m n : Store} {x y : ℕ} {B : ℕ} {u : Key → ℕ} {r t : Term}

structure Eval (D : Device) (m : Store) (r : Term) (x : ℕ) : Prop where
  ready : r.Ready D m 20 29
  value : r.val D.input m = (x : ℤ)

theorem Eval.literal (h : x ≤ D.limit) : Eval D m (.constant (x : ℤ)) x :=
  ⟨by simpa only [Term.Ready,Int.natAbs_natCast],rfl⟩

theorem Eval.reg (hs : 29 ≤ D.words) (hm : Available m u) (hu : Small u B)
    (hw : B ≤ D.limit) (k : Key) : Eval D m (.reg k.index) (u k) := by
  have h := k.low
  exact ⟨⟨by omega,.inl h,by rw [hm,Int.natAbs_natCast]; exact (hu _).trans hw⟩,hm _⟩

theorem Eval.add (hr : Eval D m r x) (ht : Eval D m t y) (h : x+y ≤ D.limit) :
    Eval D m (.op .add r t) (x+y) := by
  have he : Op.eval .add (r.val D.input m) (t.val D.input m) = (↑(x+y : ℕ)) := by
    rw [Op.eval,hr.value,ht.value,Int.natCast_add]
  exact ⟨⟨hr.ready,ht.ready,by rwa [he, Int.natAbs_natCast]⟩,he⟩

theorem Eval.mul (hr : Eval D m r x) (ht : Eval D m t y) (h : x*y ≤ D.limit) :
    Eval D m (.op .mul r t) (x*y) := by
  have he : Op.eval .mul (r.val D.input m) (t.val D.input m) = (↑(x*y : ℕ)) := by
    rw [Op.eval,hr.value,ht.value,Int.natCast_mul]
  exact ⟨⟨hr.ready,ht.ready,by rwa [he, Int.natAbs_natCast]⟩,he⟩

theorem Eval.maximum (hr : Eval D m r x) (ht : Eval D m t y) (h : 1 ≤ D.limit) :
    Eval D m (.choose (.op .lt r t) r t) (max x y) := by
  have hu : (Op.eval .lt (r.val D.input m) (t.val D.input m)).natAbs ≤ D.limit := by
    rw [Op.eval]; split <;> simp; exact h
  refine ⟨⟨⟨hr.ready,ht.ready,hu⟩, by split; exact hr.ready; exact ht.ready⟩,?_⟩
  simp only [Term.val, Op.eval, hr.value, ht.value, Int.ofNat_lt]
  by_cases he : x < y
  · simp [he, max_eq_right he.le]
  · simp [he, max_eq_left (by omega : y ≤ x)]

theorem field_eval (hs : 29 ≤ D.words) (hm : Available m u) (hb : 97 ≤ B)
    (hu : Small u B) (hbase : B^2 ≤ D.limit) (q : Field)
    (hcap : q.weight*B^2 ≤ D.limit) :
    Eval D m q.term (q.value u) ∧ q.value u ≤ q.weight*B^2 := by
  have hlarge : 4*B ≤ B^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hreg := Eval.reg hs hm hu (by omega : B ≤ D.limit)
  have h97 : Eval D m (.constant 97) 97 := Eval.literal (x := 97) (by omega)
  induction q with
  | fixed => exact ⟨h97, by rw [Field.value,Field.weight]; omega⟩
  | arg t =>
    have := hu t
    exact ⟨hreg t, by rw [Field.value,Field.weight]; omega⟩
  | second t =>
    have := hu t
    exact ⟨h97.add (hreg _) (by omega), by rw [Field.value,Field.weight]; omega⟩
  | third t =>
    have := hu t
    have h2 : Eval D m (.constant 2) 2 := Eval.literal (x := 2) (by omega)
    exact ⟨h97.add (h2.mul (hreg _) (by omega)) (by omega), by rw [Field.value,Field.weight]; omega⟩
  | start =>
    have h1 := hu .rank
    have h2 := hu .freq
    have h3 : Eval D m (.constant 3) 3 := Eval.literal (x := 3) (by omega)
    have hbig : Eval D m big (max (u .rank) (u .freq)) :=
      (hreg _).maximum (hreg _) (by omega)
    exact ⟨h97.add (h3.mul hbig (by omega)) (by omega), by rw [Field.value,Field.weight]; omega⟩
  | next q x y ih =>
    rw [Field.weight,Nat.succ_mul] at hcap
    obtain ⟨he,hh⟩ := ih (by omega)
    have hprod : u x*u y ≤ B^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (hu _) (hu _)
    exact ⟨he.add ((hreg x).mul (hreg y) (hprod.trans hbase)) (by omega),
      by rw [Field.value,Field.weight,Nat.succ_mul]; omega⟩

end Word3.Stream.Meta
