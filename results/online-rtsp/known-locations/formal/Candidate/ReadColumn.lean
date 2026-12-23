import Candidate.GridPay
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}

def limit : Nat := 2*padding-1
def payable (N K : Nat) := (K &&& repeatDigit limit N) == K

def prices : List A → Nat → List (A×Nat)
  | [],_ => []
  | a::l,u => (a,u%radix)::prices l (u/radix)

theorem cap_digit (v : payable (n+1) x=true) :
    x%radix≤2*padding ∧ payable n (x/radix)=true := by
  have k := eq_of_beq v
  have h : repeatDigit limit (n+1)=limit+radix*repeatDigit limit n := by
    have eq := repeated (()::List.replicate n ()) limit
    rw [next,←repeated,List.length_cons,List.length_replicate] at eq;exact eq
  rw [h] at k
  have low := congrArg (fun x : Nat => x%radix) k
  have high := congrArg (fun x : Nat => x >>> 128) k
  rw [show radix=2^128 from rfl,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by decide +kernel : limit<2^128)] at low
  rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show radix=2^128 from rfl,
    Nat.add_mul_div_left _ _ (show 0<2^128 from digit_pos),
    Nat.div_eq_of_lt (by decide +kernel : limit<2^128),Nat.zero_add] at high
  refine ⟨?_,beq_iff_eq.mpr high⟩
  change x%radix &&& limit = x%radix at low
  have lim := Nat.and_le_right (n:=x%radix) (m:=limit)
  rw [low] at lim
  exact Nat.le_trans lim (Nat.sub_le ..)

theorem trace_left (l : List A) (u : Nat) : (prices l u).map Prod.fst=l := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih => rw [prices,List.map_cons,ih]

theorem trace_count (l : List A) (u : Nat) : (prices l u).length=l.length := by
  have a := congrArg List.length (trace_left l u)
  rw [List.length_map] at a;exact a

theorem trace_grid (q : payable l.length u=true) :
    grid (prices l u) Prod.snd=u ∧ ∀ i∈prices l u,i.2≤2*padding := by
  induction l generalizing u with
  | nil =>
    have a : repeatDigit limit ([] : List A).length=0 := repeated .. 
    have h := eq_of_beq q
    rw [a,Nat.and_zero] at h
    exact ⟨h,fun _ m => by contradiction⟩
  | cons a l ih =>
    obtain ⟨v,k⟩ := cap_digit q
    obtain ⟨e,w⟩ := ih k
    rw [prices,next,e]
    refine ⟨Nat.mod_add_div _ _,?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|hit
    · exact v
    · exact w i hit

end OnlineRTSP.Deterministic.Columns

