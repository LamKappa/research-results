import RealT4.Trial

namespace RealT4.Probability

def packets {A : Type} (alphabet : List A) : ℕ → List (List A)
  | 0 => [[]]
  | j+1 => (alphabet ×ˢ packets alphabet j).map (fun z => z.1::z.2)

variable {A B : Type}

@[simp] theorem packets_length (a : List A) (j : ℕ) :
    (packets a j).length = a.length^j := by
  induction j with
  | zero => simp [packets]
  | succ j ih => simp [packets,List.length_product,ih,pow_succ,mul_comm]

theorem packets_mem {a : List A} {j : ℕ} {s : List A} :
    s ∈ packets a j ↔ s.length = j ∧ ∀ x ∈ s, x ∈ a := by
  induction j generalizing s with
  | zero => cases s <;> simp [packets]
  | succ j ih =>
    cases s with
    | nil => simp [packets]
    | cons x xs => simp [packets,List.mem_product,ih];tauto

theorem packets_nd {a : List A} (h : a.Nodup) (j : ℕ) : (packets a j).Nodup := by
  induction j with
  | zero => simp [packets]
  | succ j ih =>
    apply (h.product ih).map
    intro x y he
    exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2

def bitsOf (h : ℕ) := packets [false,true] h
def tapes (h r : ℕ) := packets (bitsOf h) r

def pushBit (b : Bool) (n : ℕ) := if b then n+n+1 else n+n
def number (s : List Bool) := s.foldr pushBit 0

@[simp] theorem number_nil : number [] = 0 := rfl
theorem number_cons (b : Bool) (s : List Bool) : number (b::s) = pushBit b (number s) := rfl

theorem number_lt (s : List Bool) : number s < 2^s.length := by
  induction s with
  | nil => decide
  | cons b s ih => rw [number_cons,List.length_cons,pow_succ]; cases b <;> simp [pushBit] <;>omega

theorem number_inj {a b : List Bool} (h : a.length=b.length) (he : number a = number b) :
    a=b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      rw [number_cons,number_cons] at he
      simp only [List.length_cons,Nat.succ_inj] at h
      cases x <;> cases y <;> simp only [pushBit,Bool.false_eq_true,ite_false,ite_true] at he
      all_goals first | omega | exact congrArg _ (ih h (by omega))

@[simp] theorem bits_mem {xs : List Bool} {h : ℕ} : xs ∈ bitsOf h ↔ xs.length=h := by
  rw [bitsOf,packets_mem]
  exact ⟨And.left,fun e => ⟨e,fun x _ => by cases x <;>simp⟩⟩
@[simp] theorem bits_len (h : ℕ) : (bitsOf h).length=2^h := by simp [bitsOf]
@[simp] theorem tapes_length (h r : ℕ) : (tapes h r).length=(2^h)^r := by simp [tapes]

theorem tapes_nd (h r : ℕ) : (tapes h r).Nodup :=
  packets_nd (packets_nd (by decide : [false,true].Nodup) h) r

theorem tapes_mem {z : List (List Bool)} {h r : ℕ} :
    z ∈ tapes h r ↔ z.length=r ∧ ∀ w ∈ z, w.length=h := by
  simp [tapes,packets_mem]

theorem uniform (h : ℕ) : ((bitsOf h).map number).Perm (List.range (2^h)) := by
  have nd : (bitsOf h).Nodup := packets_nd (by decide : [false,true].Nodup) h
  have u := nd.map_on (f:=number)
    (fun x hx y hy he => number_inj ((bits_mem.mp hx).trans (bits_mem.mp hy).symm) he)
  apply List.Subperm.perm_of_length_le _ (by simp)
  apply u.subperm
  intro i hi
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hi
  have := number_lt s
  rw [bits_mem.mp hs] at this
  exact List.mem_range.mpr this

theorem total_pairs (xs : List A) (ys : List B) (f : A × B → ℕ) :
    total (xs ×ˢ ys) f = total xs (fun a => total ys (fun b => f (a,b))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change total (ys.map (Prod.mk a) ++ (xs ×ˢ ys)) f = _
    rw [total_cons,←ih]
    simp [total,Function.comp_def]

theorem total_tapes (h n : ℕ) (f : List (List Bool) → ℕ) :
    total (tapes h (n+1)) f = total (tapes h n) (fun s => total (bitsOf h) (fun a => f (a::s))) := by
  rw [tapes,packets,total_map,total_pairs,total_exchange];rfl

end RealT4.Probability
