import StaticCore.TreeMinimal
namespace OnlineRTSP.Network
variable {V : Type}

def endsAt (e : Edge V) (a b : V) :=
  (e.1=a ∧ e.2=b) ∨ (e.1=b ∧ e.2=a)

def incident (e : Edge V) (a : V) := e.1=a ∨ e.2=a

theorem touches_both {e : Edge V} {a b : V} (h : endsAt e a b) :
    incident e a ∧ incident e b := by unfold endsAt at h;unfold incident;grind

def symm (f : Edge V → Rat) := ∀ x y, f (x,y)=f (y,x)

theorem end_cost {f : Edge V → Rat} (s : symm f) {e : Edge V} {a b : V}
    (h : endsAt e a b) : f e=f (a,b) := by
  rcases e with ⟨x,y⟩
  rcases h with ⟨x,y⟩|⟨x,y⟩ <;> simp only at x y <;> subst_vars
  · rfl
  · exact s _ _

def moves (v : V) : List V → Graph V
  | [] => []
  | u::xs => (v,u)::moves u xs

def endpoint (v : V) : List V → V
  | [] => v
  | u::xs => endpoint u xs

theorem moves_length (v : V) (xs : List V) : (moves v xs).length=xs.length := by
  induction xs generalizing v with
  | nil => rfl
  | cons i l ih => rw [moves,List.length_cons,ih,List.length_cons]

theorem moves_join (v : V) (xs ys : List V) :
    moves v (xs++ys) = moves v xs ++ moves (endpoint v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,moves,ih,moves,endpoint,List.cons_append]

theorem endpoint_join (v : V) (xs ys : List V) :
    endpoint v (xs++ys) = endpoint (endpoint v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,endpoint,ih,endpoint]

variable [DecidableEq V]

def endsOdd (v x y : V) := (v==x) ^^ (v==y)

def odd (v : V) : Graph V → Bool
  | [] => false
  | e::es => endsOdd v e.1 e.2 ^^ odd v es

def parity (l : Graph V) (x y : V) := ∀ v, odd v l = endsOdd v x y
def even (l : Graph V) := ∀ v, odd v l = false

theorem odd_join (v : V) (xs ys : Graph V) :
    odd v (xs++ys)=(odd v xs ^^ odd v ys) := by
  induction xs with
  | nil => simp [odd]
  | cons e es ih => rw [List.cons_append,odd,odd,ih,Bool.xor_assoc]

theorem odd_perm {l r : Graph V} (p : l.Perm r) (v : V) : odd v l=odd v r := by
  induction p with
  | nil => rfl
  | cons e h ih => rw [odd,odd,ih]
  | swap a b l =>
    simp only [odd];rw [←Bool.xor_assoc,Bool.xor_comm (endsOdd v b.1 b.2),Bool.xor_assoc]
  | trans _ _ ih jh => exact ih.trans jh

theorem even_loop (x : V) {l : Graph V} (q : even l) : parity l x x := by
  intro v;rw [q,endsOdd];simp

theorem odd_step {g g' : Graph V} {x u y : V} {e : Edge V} (q : parity g x y)
    (p : g.Perm (e::g')) (h : endsAt e x u) : parity g' u y := by
  intro v
  have a := q v
  rw [odd_perm p,odd] at a
  rcases h with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t] at a <;> unfold endsOdd at * <;>
    cases he : v==x <;> cases hu : v==u <;> cases hy : v==y <;>
    simp [he,hu,hy] at a ⊢ <;> assumption

theorem isolated_even {g : Graph V} (x : V) (off : ∀ e ∈ g, ¬incident e x) :
    odd x g=false := by
  induction g with
  | nil => rfl
  | cons e l ih =>
    have n := off e (.head _)
    have rest := ih (fun u a => off u (.tail _ a))
    have s : x ≠ e.1 := by unfold incident at n;grind
    have t : x ≠ e.2 := by unfold incident at n;grind
    simp [odd,rest,endsOdd];grind

def select (x : V) : Graph V → Option (V × Graph V)
  | [] => none
  | e::l =>
    if e.1=x then some (e.2,l)
    else if e.2=x then some (e.1,l)
    else (select x l).map (fun u => (u.1,e::u.2))

theorem isolated {x : V} {l : Graph V} (h : select x l=none) :
    ∀ e ∈ l, ¬incident e x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [select] at h
    split at h
    · contradiction
    split at h
    · contradiction
    have e := Option.map_eq_none_iff.mp h
    intro u m
    rcases List.mem_cons.mp m with rfl|m
    · unfold incident;grind
    · exact ih e u m

theorem selected {x u : V} {l h : Graph V} (m : select x l=some (u,h)) :
    ∃ e, endsAt e x u ∧ l.Perm (e::h) := by
  induction l generalizing h with
  | nil => contradiction
  | cons a l ih =>
    rw [select] at m
    split at m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj m)
      exact ⟨a,.inl ⟨by assumption,rfl⟩,.refl _⟩
    split at m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj m)
      exact ⟨a,.inr ⟨rfl,by assumption⟩,.refl _⟩
    obtain ⟨⟨v,r⟩,b,k⟩ := Option.map_eq_some_iff.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    obtain ⟨e,f,p⟩ := ih b
    exact ⟨e,f,(p.cons a).trans (.swap _ _ _)⟩

end OnlineRTSP.Network
