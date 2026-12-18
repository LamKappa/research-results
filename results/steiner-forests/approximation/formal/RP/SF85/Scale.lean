import RP.SF85.LPSize

/-! Bounds in the number of explicitly supplied vertices, edges and requests.
The multiplier is a fixed natural number, not evaluated by the program. -/
namespace R85.Matrix

def order (m v d : ℕ) := m+v+d+2

private theorem mono_base {m v d n : ℕ} (hm : m ≤ n) (hv : v ≤ n) (hd : d ≤ n) :
    baseCount m v d ≤ baseCount 1 1 1 * n^2 := by
  have h : m ≤ n^2 := hm.trans (Nat.le_self_pow (by decide) n)
  unfold baseCount
  calc
    _ ≤ n^2*2+n*(n*2+n*2) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul hd
        (Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hv)))
    _ = _ := by ring

theorem mono_count {m v d n : ℕ} (hm : m ≤ n) (hv : v ≤ n) (hd : d ≤ n) (hn : 1 ≤ n) (l : ℕ) :
    countAt m v d l ≤ countAt 1 1 1 l * n^2 := by
  have h1 := Nat.le_self_pow (by decide : 2 ≠ 0) n
  have h : m ≤ n^2 := hm.trans h1
  have hc : 3 ≤ 3*n^2 := by simpa using Nat.mul_le_mul_left 3 (hn.trans h1)
  induction l with
  | zero => exact mono_base hm hv hd
  | succ l ih =>
    rw [countAt,countAt]
    calc
      _ ≤ baseCount 1 1 1 * n^2 +
          (n*n*2+3*n^2 + slots*(n^2+n^2+countAt 1 1 1 l*n^2)) :=
        Nat.add_le_add (mono_base hm hv hd)
          (Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_right 2 (Nat.mul_le_mul hm hv)) hc)
            (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add h (hn.trans h1)) ih)))
      _ = _ := by ring

theorem order_rows_aux (m v d l : ℕ) :
    m*2+countAt m v d l ≤ (1*2+countAt 1 1 1 l) * order m v d ^ 2 := by
  let n := order m v d
  have h1 : m ≤ n := by unfold n order;omega
  have h2 : v ≤ n := by unfold n order;omega
  have h3 : d ≤ n := by unfold n order;omega
  have h4 : 1 ≤ n := by unfold n order;omega
  have hp : m ≤ n^2 := h1.trans (Nat.le_self_pow (by decide) _)
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_right _ hp).trans_eq (Nat.mul_comm ..))
    (mono_count h1 h2 h3 h4 _)

theorem order_width (m v d : ℕ) : width m v ≤ order m v d ^ 2 := by
  unfold width order
  rw [pow_two]
  refine le_trans ?_ (Nat.mul_le_mul (show m+2 ≤ m+v+d+2 by omega)
    (show v+2 ≤ m+v+d+2 by omega))
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

end R85.Matrix

namespace R85.Input.Instance
open R85.Matrix Solver
variable {n : ℕ} (a : Instance n)

def dimension := order a.edges.length n a.needs.length

theorem product_bound {n m k g : ℕ} (h : m ≤ k*n^2) (h' : g ≤ m*n^2) : g ≤ k*n^4 :=
  h'.trans ((Nat.mul_le_mul_right (n^2) h).trans_eq (by ring))

theorem size_aux (l : ℕ)
    (h : ∀ {n : ℕ} (x : Instance n), x.program.rows.length ≤
      x.edges.length*2 + countAt x.edges.length n x.needs.length l) :
    ∃ c : ℕ, ∀ {n : ℕ} (x : Instance n), x.program.rows.length ≤ c*x.dimension^2 ∧
      Matrix.Width (x.dimension^2) x.program.rows ∧
      numberOfTerms x.program.rows ≤ c*x.dimension^4 := by
  refine ⟨1*2+countAt 1 1 1 l,?_⟩
  intro n x
  have hr := (h x).trans (order_rows_aux ..)
  have hw : Matrix.Width (x.dimension^2) x.program.rows :=
    fun r h => (x.system_size.2 _ h).trans (order_width ..)
  exact ⟨hr,hw,product_bound (n:=x.dimension) hr (width_bound hw)⟩

theorem written_size :
    ∃ c : ℕ, ∀ {n : ℕ} (x : Instance n), x.program.rows.length ≤ c*x.dimension^2 ∧
      Matrix.Width (x.dimension^2) x.program.rows ∧
      numberOfTerms x.program.rows ≤ c*x.dimension^4 :=
  size_aux depth fun x => x.system_size.1

end R85.Input.Instance

namespace R85

theorem seed_lemma (m t : ℕ) (h : m ≤ t) (ht : 1 ≤ t) :
    need (m*Grid.size m) ≤ 2^261*t^4 := by
  have hm : m*Grid.size m ≤ t*(4000000000000000000000000000000000000*t) := Nat.mul_le_mul h (Nat.mul_le_mul_left _ h)
  have hp : t * t ≤ t^4 := by
    simpa only [← pow_two] using Nat.pow_le_pow_right ht (show 2 ≤ 4 by decide)
  unfold need
  calc
    _ ≤ 200000*(t*(4000000000000000000000000000000000000*t)) + 101348*(t*(4000000000000000000000000000000000000*t))*(t*(4000000000000000000000000000000000000*t)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hm)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hm)
    _ = 800000000000000000000000000000000000000000*(t*t)+1621568000000000000000000000000000000000000000000000000000000000000000000000000*t^4 := by ring
    _ ≤ 800000000000000000000000000000000000000000*t^4+1621568000000000000000000000000000000000000000000000000000000000000000000000000*t^4 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hp) le_rfl
    _ ≤ _ := by rw [← Nat.add_mul,show 261 = 250+11 by rfl,pow_add];exact Nat.mul_le_mul_right _ (by decide)

theorem need_width (m : ℕ) :
    widthOf (need (m*Grid.size m)) ≤ 261+4*widthOf m := by
  apply (width_iff ..).mpr
  rw [pow_add,Nat.mul_comm 4,pow_mul]
  exact seed_lemma m _ ((width_iff ..).mp le_rfl) (Nat.one_le_pow _ _ (by decide))

namespace Input.Instance
variable {n : ℕ} (a : Instance n)

theorem seed_bound : a.bits ≤ a.edges.length * (261+4*widthOf (a.edges.length*n)) := by
  rw [seed_size]
  exact Nat.mul_le_mul_left _ (need_width _)

theorem seed_dimension : a.bits ≤ a.edges.length * (261+8*widthOf a.dimension) := by
  have h : widthOf (a.edges.length*n) ≤ 2*widthOf a.dimension := by
    apply (width_iff ..).mpr
    rw [Nat.mul_comm 2,pow_mul,pow_two]
    have hu := (width_iff (widthOf a.dimension) a.dimension).mp le_rfl
    have hm : a.edges.length ≤ a.dimension := by unfold dimension Matrix.order;omega
    have hn : n ≤ a.dimension := by unfold dimension Matrix.order;omega
    exact Nat.mul_le_mul (hm.trans hu) (hn.trans hu)
  exact a.seed_bound.trans (Nat.mul_le_mul_left _ (by omega))

end Input.Instance
end R85
