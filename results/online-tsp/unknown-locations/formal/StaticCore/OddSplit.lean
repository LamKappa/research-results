import StaticCore.SeparationCost

namespace OnlineRTSP.Cut
open Network Join
variable {V : Type}

abbrev Finder (V : Type) := V → V → Mask V

def Finds (w : Mask V → Rat) (pick : Finder V) :=
  ∀ a b, a≠b → pick a b a=true ∧ pick a b b=false ∧
    ∀ z : Mask V, z a=true → z b=false → w (pick a b) ≤ w z

def pivot (w : Mask V → Rat) (pick : Finder V) (a b : V) (others : List V) :=
  cheapest (fun z => w (pick a z)) b others

theorem minimum_split {w : Mask V → Rat} {pick : Finder V}
    (sym : Symmetric w) (ok : Finds w pick) {a b : V} {l : List V} (nd : (a::b::l).Nodup) :
    let j := pivot w pick a b l
    let c := pick a j
    j ∈ a::b::l ∧ c a=true ∧ c j=false ∧ BestSplit w (a::b::l) c := by
  intro j c
  have f := (List.nodup_cons.mp nd).1
  have m : j ∈ b::l := cheapest_mem _ _ _
  have neq : a≠j := fun e => f (e.symm ▸ m)
  obtain ⟨x,y,_⟩ := ok a j neq
  refine ⟨.tail _ m,x,y,⟨⟨a,.head _,x⟩,j,.tail _ m,y⟩,?_⟩
  intro z sp
  have goal (u : Mask V) (hit : splits (a::b::l) u) (same : w u=w z)
      (head : u a=true) : w c ≤ w z := by
    obtain ⟨i,im,mz⟩ := hit.2
    have ne : a ≠ i := by grind
    have mem := (List.mem_cons.mp im).resolve_left (Ne.symm ne)
    have lt : w c ≤ w (pick a i) := cheapest_le (fun i => w (pick a i)) b l mem
    rw [←same]
    exact Rat.le_trans lt ((ok a i ne).2.2 _ head mz)
  cases e : z a with
  | true => exact goal z sp rfl e
  | false => exact goal (neg z) (opposite sp) (sym z) (by simp [neg,e])

def Outcome (w : Mask V → Rat) (t : List V) : Option (Mask V) → Prop
  | none => ∀ c, toggle t c=true → 1 ≤ w c
  | some c => toggle t c=true ∧ w c<1

def testSides (s : Mask V) (a b : V) (f : List V → Option (Mask V)) (t : List V) :=
  match f (t.filter s) with
  | some c => some (trim s b c)
  | none => (f (t.filter (neg s))).map (trim (neg s) a)

theorem combine_sides {t : List V} {w : Mask V → Rat} {s : Mask V} {a b : V}
    (sym : Symmetric w) (sub : Submodular w) (tot : EvenSet t) (best : BestSplit w t s)
    (left : a ∈ t) (right : b ∈ t) (inside : s a=true) (outside : s b=false)
    (e : toggle t s=false) {f : List V → Option (Mask V)}
    (first : Outcome w (t.filter s) (f (t.filter s)))
    (second : Outcome w (t.filter (neg s)) (f (t.filter (neg s)))) :
    Outcome w t (testSides s a b f t) := by
  have p : EvenSet (t.filter s) := (toggle_side ..).trans e
  have q : EvenSet (t.filter (neg s)) := (toggle_side ..).trans ((toggle_neg tot s).trans e)
  unfold testSides
  cases k : f (t.filter s) with
  | some c =>
    rw [k] at first
    have ⟨t,u⟩ := recover sym sub best p right outside first.1
    exact ⟨t,by have := first.2;grind⟩
  | none =>
    rw [k,Outcome] at first
    dsimp only
    cases y : f (t.filter (neg s)) with
    | some c =>
      rw [y] at second
      have ⟨v,u⟩ := recover sym sub (opposite_best sym best) q left
        (show neg s a=false by simp [neg,inside]) second.1
      exact ⟨v,by have := second.2;grind⟩
    | none =>
      rw [y,Outcome] at second
      intro v h
      have z := split_toggle t s v
      rw [h] at z
      by_cases a : toggle (t.filter s) v=true
      · exact first v a
      · apply second;grind

def search (w : Mask V → Rat) (pick : Finder V) : Nat → List V → Option (Mask V)
  | 0,_ => none
  | _+1,[] | _+1,[_] => none
  | n+1,a::b::l =>
      let i := pivot w pick a b l
      let s := pick a i
      if 1 ≤ w s then none
      else if toggle (a::b::l) s then some s
      else testSides s a i (search w pick n) (a::b::l)

theorem cut_correct {w : Mask V → Rat} {pick : Finder V} (sym : Symmetric w)
    (sub : Submodular w) (right : Finds w pick) {n : Nat} {t : List V}
    (room : t.length ≤ n) (nd : t.Nodup) (h : EvenSet t) :
    Outcome w t (search w pick n t) := by
  induction n generalizing t with
  | zero =>
    have e : t=[] := List.length_eq_zero_iff.mp (by omega)
    subst t;intro c p;contradiction
  | succ n ih =>
    cases t with
    | nil => intro c p;contradiction
    | cons a l =>
      cases l with
      | nil => contradiction
      | cons b l =>
        have ⟨m,x,y,best⟩ := minimum_split sym right nd
        rw [search]
        split
        · rename_i large
          intro c v
          exact Rat.le_trans large (best.2 c (odd_splits h v))
        split
        · rename_i small odd
          exact ⟨odd,by grind⟩
        · rename_i e
          have even := Bool.eq_false_iff.mpr e
          refine combine_sides sym sub h best (.head _) m x y even ?_ ?_
          · have lt := less_filter best.1
            exact ih (by omega) (nd.filter _) ((toggle_side ..).trans even)
          · have lt := less_filter (opposite best.1)
            exact ih (by omega) (nd.filter _)
              ((toggle_side ..).trans ((toggle_neg h _).trans even))

end OnlineRTSP.Cut
