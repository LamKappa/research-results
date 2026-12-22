import RP.SF167.TableBits
namespace R67.Wire

abbrev Stream := List Bool
def Separate {X : Type} (f : X → Stream) : Prop :=
  ∀ ⦃x y : X⦄ ⦃p q : Stream⦄, f x ++ p = f y ++ q → x=y ∧ p=q

theorem Separate.injective {X : Type} {f : X → Stream} (h : Separate f) :
    Function.Injective f := fun _ _ he => (h (congrArg (· ++ ([]:Stream)) he)).1

def count : ℕ → Stream
  | 0 => [false]
  | n+1 => true :: count n

theorem count_size (n : ℕ) : (count n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,List.length_cons,ih]

theorem count_sep : Separate count := by
  intro x y p q e
  induction x generalizing y with
  | zero => cases y <;> simp_all [count]
  | succ x ih =>
    cases y with
    | zero => simp [count] at e
    | succ y =>
      obtain ⟨he,hq⟩ := ih (y:=y) (List.cons.inj e).2
      exact ⟨congrArg Nat.succ he,hq⟩

def binary : ℕ → ℕ → Stream
  | 0,_ => []
  | w+1,k => decide (k%2=1) :: binary w (k/2)

theorem binary_size (w k : ℕ) : (binary w k).length = w := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih => rw [binary,List.length_cons,ih]

theorem binary_sep {w x y : ℕ} {p q : Stream}
    (hx : x < 2^w) (hy : y < 2^w) (h : binary w x ++ p = binary w y ++ q) :
    x=y ∧ p=q := by
  induction w generalizing x y with
  | zero =>
    rw [pow_zero] at hx hy
    exact ⟨by omega,h⟩
  | succ w ih =>
    obtain ⟨hs,ht⟩ := List.cons.inj h
    rw [pow_succ] at hx hy
    obtain ⟨hk,hw⟩ := ih (x:=x/2) (y:=y/2) (by omega) (by omega) ht
    have hb : (x%2=1) ↔ (y%2=1) := by
      change decide (x%2=1)=decide (y%2=1) at hs
      simpa using hs
    exact ⟨by omega,hw⟩

def nat (x : ℕ) := count (widthOf (x+1)) ++ binary (widthOf (x+1)) x

theorem nat_size (x : ℕ) : (nat x).length = 2*widthOf (x+1)+1 := by
  rw [nat,List.length_append,count_size,binary_size];omega

theorem nat_bound {n b : ℕ} (h : n ≤ 2^b) :
    (nat n).length ≤ 2*b+3 := by
  have hl : widthOf (n+1) ≤ b+1 := by
    rw [width_iff,pow_succ]
    have hp := Nat.one_le_pow b 2 (by decide)
    omega
  rw [nat_size];omega

theorem nat_sep : Separate nat := by
  intro x y p q e
  simp only [nat,List.append_assoc] at e
  obtain ⟨hw,ht⟩ := count_sep e
  rw [hw] at ht
  exact binary_sep (by rw [← hw];exact (width_iff ..).mp le_rfl) ((width_iff ..).mp le_rfl) ht

def rat (x : ℚ) := decide (x.num<0) :: (nat x.num.natAbs ++ nat x.den)

theorem rat_sep : Separate rat := by
  intro x y p q e
  simp only [rat,List.cons_append,List.append_assoc,List.cons.injEq] at e
  obtain ⟨ha,hb⟩ := nat_sep e.2
  obtain ⟨hc,hd⟩ := nat_sep hb
  have hn : x.num<0 ↔ y.num<0 := by simpa using e.1
  exact ⟨Rat.ext (by omega) hc,hd⟩

theorem rat_size {x : ℚ} {b : ℕ} (h : Fits b x) : (rat x).length ≤ 4*b+7 := by
  rw [rat,List.length_cons,List.length_append]
  have h1 := nat_bound h.1
  have h2 := nat_bound h.2
  omega

def many {X : Type} (f : X → Stream) : List X → Stream
  | [] => [false]
  | x::l => true :: (f x ++ many f l)

theorem many_sep {X : Type} {f : X → Stream} (h : Separate f) : Separate (many f) := by
  intro x y p q he
  induction x generalizing y with
  | nil => cases y <;> simp_all [many]
  | cons x l ih =>
    cases y with
    | nil => simp [many] at he
    | cons y t =>
      simp only [many,List.cons_append,List.append_assoc,List.cons.injEq,true_and] at he
      obtain ⟨rfl,hr⟩ := h he
      obtain ⟨rfl,rfl⟩ := ih hr
      exact ⟨rfl,rfl⟩

theorem many_size {X : Type} {f : X → Stream} {b : ℕ} {l : List X}
    (h : ∀ x ∈ l, (f x).length ≤ b) : (many f l).length ≤ 1+l.length*(b+1) := by
  induction l with
  | nil => simp [many]
  | cons x l ih =>
    rw [many,List.length_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have he := ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))
    have hx := h x (List.mem_cons_self ..)
    omega

end R67.Wire
