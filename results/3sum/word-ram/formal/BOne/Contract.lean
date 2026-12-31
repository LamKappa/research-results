import Word3.Contract

/-! Frozen finite target. No proof of existence is assumed. -/
namespace BOne
open Word3

def Meets (code : Ram.Code) (κ w d C : Nat) : Prop :=
  ∀ (n : Nat) (x : Instance), Admissible x n κ w →
  ∃ out s t, Completion code n d x out s t ∧
    total n s t ^ 10000 ≤ C * (n+2)^18158 ∧
    s^100000 ≤ C * (n+2)^162883

def ThreeList : Prop := ∀ κ w : Nat, 0 < κ →
  ∃ (code : Ram.Code) (d C : Nat), 0 < d ∧ 0 < C ∧ Meets code κ w d C

structure Single where
  len : Nat
  val : Fin len → Int
  f : Fin len → Int
  g : Fin len → Int

abbrev Single.input (x : Single) : Instance :=
  ⟨x.len,x.len,x.len,x.val,x.val,(fun k => - x.val k),x.f,x.g⟩

def Single.triples (x : Single) (k : Fin x.len) :=
  (x.input.pairs k).filter (fun (i,j) => i != j && i != k && j != k)

def Single.answers (x : Single) (out : Ram.Store) : Prop :=
  ∀ k : Fin x.len,
    out (4*k.val) = ((x.triples k).length : Int) ∧
    out (4*k.val+1) = ((x.triples k).map (fun (i,j) => x.f i * x.g j)).sum ∧
    (if x.triples k = [] then out (4*k.val+2) = 0 ∧ out (4*k.val+3) = 0
     else ∃ i j, (i,j) ∈ x.triples k ∧
       out (4*k.val+2) = (i.val : Int)+1 ∧ out (4*k.val+3) = (j.val : Int)+1)

def SingleList : Prop := ∀ κ w : Nat, 0 < κ →
  ∃ (code : Ram.Code) (d C : Nat), 0 < d ∧ 0 < C ∧
    ∀ n (x : Single), Admissible x.input n κ w →
      ∃ out s t, code.size ≤ limit n d ∧ s ≤ limit n d ∧ inputWords n ≤ limit n d ∧
        Ram.Fits (limit n d) (x.input.tape n) ∧
        Ram.Run (x.input.tape n) (inputWords n) s (limit n d) code zero out t ∧
        4*x.len ≤ s ∧ x.answers out ∧
        total n s t ^ 10000 ≤ C * (n+2)^18158 ∧
        s^100000 ≤ C * (n+2)^162883

theorem Single.mem_triples (x : Single) (k i j : Fin x.len) :
    (i,j) ∈ x.triples k ↔ x.val i + x.val j + x.val k = 0 ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  rw [triples,List.mem_filter,Instance.mem_pairs]
  change (x.val i + x.val j = -x.val k ∧ _) ↔ _
  simp only [Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨e,⟨u,v⟩,w⟩
    exact ⟨by omega,u,v,w⟩
  · rintro ⟨e,u,v,w⟩
    exact ⟨by omega,⟨u,v⟩,w⟩

end BOne
#print axioms BOne.Single.mem_triples
#print axioms Word3.Completion.deterministic
