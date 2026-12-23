import Candidate.ReadColumn
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}

def read (u j : Nat) := (u/radix^j)%radix

theorem read_next (u j : Nat) : read u (j+1)=read (u/radix) j := by
  rw [read,read,Nat.pow_succ,Nat.mul_comm,Nat.div_div_eq_div_mul]

theorem read_visible {a : A} (m : l[i]?=some a) (v : Nat) : (a,read v i)∈prices l v := by
  induction l generalizing i v with
  | nil => simp at m
  | cons z l ih =>
    rw [prices]
    cases i with
    | zero =>
      obtain rfl := Option.some.inj m
      simp [read]
    | succ i =>
      rw [read_next]
      exact .tail _ (ih m _)

theorem read_size (p : payable n u=true) (k : i<n) : read u i≤2*padding := by
  have v : payable (List.range n).length u=true := by rw [List.length_range];exact p
  have m : (List.range n)[i]?=some i := List.getElem?_range k
  exact (trace_grid v).2 _ (read_visible m u)

theorem read_complete (p : payable n u=true) : grid (List.range n) (read u)=u := by
  induction n generalizing u with
  | zero =>
    have h := eq_of_beq p
    have off : repeatDigit limit 0=0 := by decide +kernel
    rw [off,Nat.and_zero] at h;exact h
  | succ n ih =>
    rw [List.range_succ_eq_map,next,grid_map]
    simp only [read_next]
    rw [ih (cap_digit p).2,read,Nat.pow_zero,Nat.div_one,Nat.mod_add_div]

def paidDot (l : List A) (f : A→Record16) (w : List B) (g : B→Record16) (u : Nat) :=
  let N := rep w.length l.length
  let R := grid l (fun i => norm (f i))*N+
    repeatDigit 1 l.length*grid w (fun j => norm (g j)) l.length
  payable l.length u &&
    checked (l.length*w.length) (firstLine l f w g) (R*offset+u*N*step)

theorem square_prices (l : List A) (f : A→Record16) (w : List B) (g : B→Record16)
    (u : Nat) :
    square (prices l u) (fun p => f p.1) w g features=square l f w g features := by
  have col (v : Coord) :
      grid (prices l u) (fun p => ticket (v (f p.1)))=grid l (fun i => ticket (v (f i))) := by
    have q := grid_map (prices l u) (fun i => ticket (v (f i))) Prod.fst 1
    rw [trace_left] at q;exact q.symm
  unfold square
  simp only [trace_count,col]

theorem read_entries {f : A→Record16} {g : B→Record16} {a : A}
    (lc : ∀ a∈l,covered (f a)=true) (rc : ∀ b∈w,covered (g b)=true)
    (ok : paidDot l f w g u=true) (m : l[i]?=some a) :
    ∀ j∈w,products (f a) (g j)≤priceAt (read u i) := by
  obtain ⟨q,test⟩ := Bool.and_eq_true_iff.mp ok
  have check : rectangle (prices l u) (fun p => f p.1) w g Prod.snd=true := by
    have fee := grid_map (prices l u) (fun i => norm (f i)) Prod.fst 1
    rw [trace_left] at fee
    unfold rectangle firstLine secondLine
    rw [trace_count,square_prices,←fee,(trace_grid q).1]
    exact test
  have k : 0<(prices l u).length := List.length_pos_of_mem (read_visible m u)
  apply columns_paid k _ rc (trace_grid q).2 check (a,read u i) (read_visible m u)
  intro j h;apply lc;rw [←trace_left l u]
  exact List.mem_map_of_mem h

end OnlineRTSP.Deterministic.Columns

